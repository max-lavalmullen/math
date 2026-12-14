import MathProofs.SequentialRobustLearning

/-! A fixed-point arithmetic layer for an untrusted interval-certificate
generator. The two endpoints are integers on an exact 2^-128 grid. -/
namespace MathProofs.SequentialRobustLearning

structure DyadicBox where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

namespace DyadicBox
set_option maxHeartbeats 800000

def scale : ℤ := 2^128

theorem scale_pos : 0 < scale := by norm_num [scale]

theorem scaleR_pos : 0 < (scale : ℝ) := by exact_mod_cast scale_pos

def ceilQuot (n d : ℤ) : ℤ := -((-n)/d)

noncomputable def lower (I : DyadicBox) : ℝ := (I.lo : ℝ) / (scale : ℝ)
noncomputable def upper (I : DyadicBox) : ℝ := (I.hi : ℝ) / (scale : ℝ)
def Holds (I : DyadicBox) (x : ℝ) : Prop := lower I ≤ x ∧ x ≤ upper I

theorem cast_floor_le (n d : ℤ) (hd : 0 < d) : ((n/d : ℤ) : ℝ) ≤ (n:ℝ)/(d:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast Int.ediv_mul_le n hd.ne'

theorem le_cast_ceil (n d : ℤ) (hd : 0 < d) : (n:ℝ)/(d:ℝ) ≤ (ceilQuot n d : ℝ) := by
  have h := cast_floor_le (-n) d hd
  unfold ceilQuot
  push_cast at h ⊢
  rw [neg_div] at h
  linarith only [h]

def point (n : ℤ) : DyadicBox := ⟨n,n⟩
def integer (n : ℤ) : DyadicBox := point (n*scale)
def ratio (n d : ℤ) : DyadicBox := ⟨n*scale/d,ceilQuot (n*scale) d⟩

theorem holds_point (n : ℤ) : (point n).Holds ((n:ℝ)/(scale:ℝ)) := ⟨le_rfl,le_rfl⟩

theorem holds_integer (n : ℤ) : (integer n).Holds (n:ℝ) := by
  have h := holds_point (n*scale)
  push_cast at h
  simpa [integer,scaleR_pos.ne'] using h

theorem holds_ratio (n d : ℤ) (hd : 0 < d) : (ratio n d).Holds ((n:ℝ)/(d:ℝ)) := by
  have h := cast_floor_le (n*scale) d hd
  have h' := le_cast_ceil (n*scale) d hd
  push_cast at h h'
  refine ⟨(div_le_iff₀ scaleR_pos).mpr ?_,(le_div_iff₀ scaleR_pos).mpr ?_⟩
  · calc
      _ ≤ (n:ℝ)*(scale:ℝ)/(d:ℝ) := h
      _ = (n:ℝ)/(d:ℝ)*(scale:ℝ) := by ring
  · calc
      _ = (n:ℝ)*(scale:ℝ)/(d:ℝ) := by ring
      _ ≤ _ := h'

def add (A B : DyadicBox) : DyadicBox := ⟨A.lo+B.lo,A.hi+B.hi⟩
def neg (A : DyadicBox) : DyadicBox := ⟨-A.hi,-A.lo⟩
def sub (A B : DyadicBox) : DyadicBox := add A (neg B)

theorem holds_add {A B : DyadicBox} {x y : ℝ} (hx : A.Holds x) (hy : B.Holds y) :
    (A.add B).Holds (x+y) := by
  unfold Holds lower upper add at *
  push_cast
  rw [add_div,add_div]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem holds_neg {A : DyadicBox} {x : ℝ} (hx : A.Holds x) : A.neg.Holds (-x) := by
  unfold Holds lower upper neg at *
  push_cast
  rw [neg_div,neg_div]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem holds_sub {A B : DyadicBox} {x y : ℝ} (hx : A.Holds x) (hy : B.Holds y) :
    (A.sub B).Holds (x-y) := holds_add hx (holds_neg hy)

def min4 {T : Type*} [Min T] (a b c d : T) := min (min a b) (min c d)
def max4 {T : Type*} [Max T] (a b c d : T) := max (max a b) (max c d)

def mul (A B : DyadicBox) : DyadicBox :=
  ⟨min4 (A.lo*B.lo) (A.lo*B.hi) (A.hi*B.lo) (A.hi*B.hi) / scale,
   ceilQuot (max4 (A.lo*B.lo) (A.lo*B.hi) (A.hi*B.lo) (A.hi*B.hi)) scale⟩

private theorem four_corners {a b c d x y : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hcy : c ≤ y) (hyd : y ≤ d) :
    min4 (a*c) (a*d) (b*c) (b*d) ≤ x*y ∧ x*y ≤ max4 (a*c) (a*d) (b*c) (b*d) := by
  constructor
  · unfold min4
    by_cases hx : 0 ≤ x
    · apply le_trans _ (mul_le_mul_of_nonneg_left hcy hx)
      by_cases hc : 0 ≤ c
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right hax hc)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hc))
    · apply le_trans _ (mul_le_mul_of_nonpos_left hyd (le_of_not_ge hx))
      by_cases hd : 0 ≤ d
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right hax hd)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hd))
  · unfold max4
    by_cases hx : 0 ≤ x
    · apply le_trans (mul_le_mul_of_nonneg_left hyd hx)
      by_cases hd : 0 ≤ d
      · exact (mul_le_mul_of_nonneg_right hxb hd).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (mul_le_mul_of_nonpos_right hax (le_of_not_ge hd)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · apply le_trans (mul_le_mul_of_nonpos_left hcy (le_of_not_ge hx))
      by_cases hc : 0 ≤ c
      · exact (mul_le_mul_of_nonneg_right hxb hc).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (mul_le_mul_of_nonpos_right hax (le_of_not_ge hc)).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem holds_mul {A B : DyadicBox} {x y : ℝ} (hx : A.Holds x) (hy : B.Holds y) :
    (A.mul B).Holds (x*y) := by
  rcases hx with ⟨hx₁,hx₂⟩
  rcases hy with ⟨hy₁,hy₂⟩
  have hp := scaleR_pos
  have h := four_corners ((div_le_iff₀ hp).mp hx₁) ((le_div_iff₀ hp).mp hx₂)
    ((div_le_iff₀ hp).mp hy₁) ((le_div_iff₀ hp).mp hy₂)
  unfold Holds lower upper mul
  constructor
  · apply (div_le_iff₀ hp).mpr
    refine (cast_floor_le _ scale scale_pos).trans ((div_le_iff₀ hp).mpr ?_)
    convert h.1 using 1
    · simp [min4,Int.cast_min,Int.cast_mul,min_assoc]
    · ring
  · apply (le_div_iff₀ hp).mpr
    refine ((le_div_iff₀ hp).mpr ?_).trans (le_cast_ceil _ scale scale_pos)
    convert h.2 using 1
    · ring
    · simp [max4,Int.cast_max,Int.cast_mul,max_assoc]

def divInt (A : DyadicBox) (d : ℤ) : DyadicBox := ⟨A.lo/d,ceilQuot A.hi d⟩

theorem holds_divInt {A : DyadicBox} {x : ℝ} (hx : A.Holds x) {d : ℤ} (hd : 0 < d) :
    (A.divInt d).Holds (x/(d:ℝ)) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp := scaleR_pos
  unfold Holds lower upper at hx
  unfold Holds lower upper divInt
  constructor
  · calc
      _ ≤ ((A.lo:ℝ)/(d:ℝ))/(scale:ℝ) := div_le_div_of_nonneg_right (cast_floor_le _ d hd) hp.le
      _ = ((A.lo:ℝ)/(scale:ℝ))/(d:ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hx.1 hdR.le
  · calc
      _ ≤ ((A.hi:ℝ)/(scale:ℝ))/(d:ℝ) := div_le_div_of_nonneg_right hx.2 hdR.le
      _ = ((A.hi:ℝ)/(d:ℝ))/(scale:ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_cast_ceil _ d hd) hp.le

def invPos (A : DyadicBox) : DyadicBox := ⟨scale*scale/A.hi,ceilQuot (scale*scale) A.lo⟩
def divPos (A B : DyadicBox) : DyadicBox := A.mul B.invPos

theorem holds_invPos {A : DyadicBox} {x : ℝ} (hx : A.Holds x) (hA : 0 < A.lo) :
    A.invPos.Holds (1/x) := by
  have hl : 0 < (A.lo:ℝ) := by exact_mod_cast hA
  have hp := scaleR_pos
  unfold Holds lower upper at hx
  have hx' : 0 < x := (div_pos hl hp).trans_le hx.1
  have hh : 0 < (A.hi:ℝ) := by linarith only [(le_div_iff₀ hp).mp hx.2,mul_pos hx' hp]
  have hhI : 0 < A.hi := by exact_mod_cast hh
  unfold Holds lower upper invPos
  constructor
  · calc
      _ ≤ (((scale:ℝ)*(scale:ℝ))/(A.hi:ℝ))/(scale:ℝ) := by
        apply div_le_div_of_nonneg_right _ hp.le
        exact_mod_cast cast_floor_le (scale*scale) A.hi hhI
      _ = 1/((A.hi:ℝ)/(scale:ℝ)) := by field_simp [hp.ne',hh.ne']; ring
      _ ≤ _ := one_div_le_one_div_of_le hx' hx.2
  · calc
      _ ≤ 1/((A.lo:ℝ)/(scale:ℝ)) := one_div_le_one_div_of_le (div_pos hl hp) hx.1
      _ = (((scale:ℝ)*(scale:ℝ))/(A.lo:ℝ))/(scale:ℝ) := by field_simp [hp.ne',hl.ne']; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hp.le
        exact_mod_cast le_cast_ceil (scale*scale) A.lo hA

theorem holds_divPos {A B : DyadicBox} {x y : ℝ} (hx : A.Holds x) (hy : B.Holds y) (hB : 0 < B.lo) :
    (A.divPos B).Holds (x/y) := by
  simpa [divPos,div_eq_mul_inv] using holds_mul hx (holds_invPos hy hB)

theorem holds_of_scaled_bounds {A : DyadicBox} {x : ℝ}
    (hl : (A.lo:ℝ) ≤ x*(scale:ℝ)) (hh : x*(scale:ℝ) ≤ (A.hi:ℝ)) : A.Holds x :=
  ⟨(div_le_iff₀ scaleR_pos).mpr hl,(le_div_iff₀ scaleR_pos).mpr hh⟩

#print axioms holds_ratio
#print axioms holds_mul
#print axioms holds_divInt
#print axioms holds_divPos
end DyadicBox
end MathProofs.SequentialRobustLearning
