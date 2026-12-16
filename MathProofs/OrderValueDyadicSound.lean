import Mathlib.Tactic
import MathProofs.OrderValueDyadic
import MathProofs.OrderValueBoxCombined

namespace OrderValueDyadic
open OrderValueBox

lemma S_pos : 0<S := by decide

def scaled (x : ℤ) : ℚ := (x : ℚ)/(S : ℚ)
def realBox (b : IB) : Box := ⟨scaled b.lo,scaled b.hi⟩
def DH (b : IB) (x : ℝ) : Prop := Holds (realBox b) x

lemma spQ : (0:ℚ)<(S:ℚ) := by exact_mod_cast S_pos

lemma scaled_add (a b : ℤ) : scaled (a+b)=scaled a+scaled b := by
  unfold scaled
  rw [Int.cast_add,add_div]

lemma scaled_neg (a : ℤ) : scaled (-a) = -scaled a := by
  simp [scaled, neg_div]

lemma scaled_mono : Monotone scaled := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) spQ.le

@[simp] lemma scaled_min (a b : ℤ) : scaled (min a b) = min (scaled a) (scaled b) :=
  scaled_mono.map_min

@[simp] lemma scaled_max (a b : ℤ) : scaled (max a b) = max (scaled a) (scaled b) :=
  scaled_mono.map_max

@[simp] lemma scaled_zero : scaled 0 = 0 := by simp [scaled, neg_div]

@[simp] lemma scaled_one : scaled S=1 := div_self spQ.ne'

@[simp] lemma scaled_half : scaled (S/2)=1/2 := by norm_num [scaled,S]

lemma floor_scaled (a b : ℤ) : scaled (a*b/S) ≤ scaled a*scaled b := by
  have I : ((a*b/S : ℤ):ℚ)*(S:ℚ) ≤ (a:ℚ)*(b:ℚ) := by
    exact_mod_cast Int.ediv_mul_le (a*b) S_pos.ne'
  unfold scaled
  apply (div_le_iff₀ spQ).mpr
  rw [← mul_div_assoc,div_mul_cancel₀ _ spQ.ne']
  simpa only [div_mul_eq_mul_div] using (le_div_iff₀ spQ).mpr I

lemma upper_scaled (a b : ℤ) : scaled a*scaled b ≤ scaled (up (a*b) S) := by
  have I : (a:ℚ)*(b:ℚ) ≤ (up (a*b) S:ℤ)*(S:ℚ) := by
    exact_mod_cast (up_bounds (a*b) S S_pos).1
  unfold scaled
  apply (le_div_iff₀ spQ).mpr
  rw [←mul_div_assoc,div_mul_cancel₀ _ spQ.ne']
  simpa only [div_mul_eq_mul_div] using (div_le_iff₀ spQ).mpr I

lemma add_sound {a b : IB} {x y : ℝ} (hx : DH a x) (hy : DH b y) : DH (add a b) (x+y) := by
  simpa only [DH, realBox, add, OrderValueBox.plus, scaled_add] using plus_holds hx hy

lemma neg_sound {a : IB} {x : ℝ} (hx : DH a x) : DH (neg a) (-x) := by
  simpa only [DH, realBox, neg, OrderValueBox.neg, scaled_neg] using neg_holds hx

lemma min_sound {a b : IB} {x y : ℝ} (hx : DH a x) (hy : DH b y) :
    DH (minBox a b) (min x y) := by
  simpa only [DH, realBox, minBox, lowerMin, scaled_min] using lowerMin_holds hx hy

lemma maxZero_sound {a : IB} {x : ℝ} (hx : DH a x) : DH (maxZero a) (max 0 x) := by
  simpa only [DH, realBox, maxZero, nilmax, scaled_max, scaled_zero] using nilmax_holds hx

lemma mul_sound {a b : IB} {x y : ℝ} (hx : DH a x) (hy : DH b y) : DH (mul a b) (x*y) := by
  have lo : scaled (min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) / S)
      ≤ (OrderValueBox.mul (realBox a) (realBox b)).lo := by
    have eq (k l : ℤ) : min k l / S = min (k/S) (l/S) := (show Monotone (fun x : ℤ => x / S) from fun _ _ h => Int.ediv_le_ediv S_pos h).map_min
    simp only [OrderValueBox.mul,realBox,eq,scaled_min]
    exact min_le_min (min_le_min (floor_scaled _ _) (floor_scaled _ _))
      (min_le_min (floor_scaled _ _) (floor_scaled _ _))
  have hi : (OrderValueBox.mul (realBox a) (realBox b)).hi ≤
      scaled (up (max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))) S) := by
    have mon : Monotone (fun v => up v S) := by
      intro m n H
      exact neg_le_neg (Int.ediv_le_ediv S_pos (neg_le_neg H))
    have eq (x y : ℤ) : up (max x y) S = max (up x S) (up y S) := mon.map_max
    simp only [OrderValueBox.mul,realBox,eq,scaled_max]
    exact max_le_max (max_le_max (upper_scaled _ _) (upper_scaled _ _))
      (max_le_max (upper_scaled _ _) (upper_scaled _ _))
  have I := mul_holds hx hy
  exact ⟨(Rat.cast_le.mpr lo).trans I.1, I.2.trans (Rat.cast_le.mpr hi)⟩

lemma ratio_sound {n d : ℤ} {e t s : ℝ} (he : e ≤ (scaled n : ℝ))
    (hd : (scaled d : ℝ) ≤ t) (hs : 0≤s) (h1 : s≤1) (ht : t*s≤e) :
    s≤(scaled (cappedRatioHigh n d):ℝ) := by
  unfold cappedRatioHigh
  split_ifs with hp
  · rw [scaled_min,scaled_one,Rat.cast_min,Rat.cast_one]
    refine le_min h1 ?_
    have dp : (0:ℝ)<(d:ℝ) := by exact_mod_cast hp
    have sc := (mul_le_mul_of_nonneg_right hd hs).trans (ht.trans he)
    have uu : ((n:ℤ):ℝ)*(S:ℝ) ≤ (up (n*S) d:ℤ)*(d:ℝ) := by
      exact_mod_cast (up_bounds (n*S) d hp).1
    have sp : (0:ℝ)<(S:ℝ) := by exact_mod_cast S_pos
    simp only [scaled,Rat.cast_div,Rat.cast_intCast] at sc ⊢
    apply (le_div_iff₀ sp).mpr
    apply le_of_mul_le_mul_right _ dp
    have q : (d:ℝ)*s ≤ (n:ℝ) := by
      rw [div_mul_eq_mul_div] at sc
      exact (div_le_div_iff_of_pos_right sp).mp sc
    calc
      _ = ((d:ℝ)*s)*(S:ℝ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right q sp.le).trans uu
  · simpa using h1


lemma row_sound
    {bμ bcap blvl bmean bw bz bspace bgap brat bk : IB}
    {μ cap lvl loMean w z space gap rat k q r J H : ℝ}
    (tμ : DH bμ μ) (tc : DH bcap cap) (tl : DH blvl lvl)
    (tm : DH bmean loMean) (tw : DH bw w) (tz : DH bz z)
    (te : DH bspace space) (tg : DH bgap gap)
    (tt : DH brat rat) (tk : DH bk k)
    (R : RowHyp μ cap lvl loMean w z space gap rat k q r J H) :
    let out := upperRow bμ bcap blvl bmean bw bz bspace bgap brat bk
    J ≤ (scaled out.1 : ℝ) ∧ (scaled out.2 : ℝ) ≤ H := by
  let cr := cappedRatioHigh bspace.hi bgap.lo
  let U := (mul bk (minBox brat ⟨cr,cr⟩)).hi
  have Q := ratio_sound te.2 tg.1 R.q0 R.q1 R.qg
  have kk : DH (minBox brat ⟨cr,cr⟩) (min rat (scaled cr : ℝ)) :=
    min_sound tt ⟨le_rfl, le_rfl⟩
  have smax := (mul_sound tk kk).2
  have s_le : k*q ≤ (scaled U : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_min R.qr Q) R.k0).trans smax
  let delta := maxZero (add bmean (neg (mul (add bw bz) ⟨S/2,S/2⟩)))
  let mid := add blvl delta
  let exc := maxZero (add bμ (neg bcap))
  let width := min (max (-(add bw (neg bz)).lo) (add bw (neg bz)).hi) bmean.hi
  let t := max 0 (loMean-(w+z)*(1/2))
  have t0 : 0≤t := le_max_left _ _
  have T : DH delta t := by
    have hf : DH ⟨S/2,S/2⟩ (1/2:ℝ) := by norm_num [DH,Holds,realBox]
    simpa only [t,delta, sub_eq_add_neg] using
      maxZero_sound (add_sound tm (neg_sound (mul_sound (add_sound tw tz) hf)))
  have E : DH exc (max 0 (μ-cap)) := by
    simpa only [exc,sub_eq_add_neg] using maxZero_sound (add_sound tμ (neg_sound tc))
  have M : DH mid (lvl+t) := add_sound tl T
  have D : DH (add bw (neg bz)) (w-z) := by
    simpa only [sub_eq_add_neg] using add_sound tw (neg_sound tz)
  have W : |w-z| ≤ (scaled width : ℝ) := by
    simp only [width,scaled_min,scaled_max,scaled_neg,Rat.cast_min,Rat.cast_max,Rat.cast_neg]
    exact le_min (abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa only [neg_neg] using D.1),
        D.2.trans (le_max_right _ _)⟩) (R.width.trans tm.2)
  have r1 : r≤1 := R.rs.trans (mul_le_one₀ R.k1 R.q0 R.q1)
  have rcap := ratio_sound E.2 T.1 R.r0 r1 R.limit
  have RB : r≤(scaled (min U (cappedRatioHigh exc.hi delta.lo)) : ℝ) := by
    rw [scaled_min,Rat.cast_min]
    exact le_min (R.rs.trans s_le) rcap
  have Prod : t*(k*q) ≤ (scaled (up (delta.hi*U) S):ℝ) := by
    calc
      _ ≤ (scaled delta.hi : ℝ)*(scaled U : ℝ) :=
        mul_le_mul T.2 s_le (mul_nonneg R.k0 R.q0) (t0.trans T.2)
      _ ≤ _ := by exact_mod_cast upper_scaled delta.hi U
  change J ≤ (scaled (up (width*min U (cappedRatioHigh exc.hi delta.lo)) S):ℝ) ∧
    (scaled (max mid.lo (max bμ.lo (mid.lo+max 0 (exc.lo-up (delta.hi*U) S)))):ℝ) ≤ H
  refine ⟨?_,?_⟩
  · rw [R.tent]
    exact (mul_le_mul W RB R.r0 ((abs_nonneg (w-z)).trans W)).trans
      (by exact_mod_cast upper_scaled width (min U (cappedRatioHigh exc.hi delta.lo)))
  · simp only [Int.sub_eq_add_neg,scaled_add,scaled_max,scaled_neg,scaled_zero,
      Rat.cast_max,Rat.cast_zero,Rat.cast_add,Rat.cast_neg]
    exact max_le (M.1.trans (le_trans (le_add_of_nonneg_right (le_max_left _ _)) R.stop))
      (max_le (tμ.1.trans R.mean)
        ((add_le_add M.1 (max_le_max le_rfl (sub_le_sub E.1 Prod))).trans R.stop))

#print axioms row_sound
#print axioms mul_sound
#print axioms ratio_sound
end OrderValueDyadic
