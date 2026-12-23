import MathProofs.OrderValueSharpGlobal.Core.SharpIntervals
namespace SharpIntervals
open OrderValue

structure Sl where
  l : B
  r : B
  d : B

def Satisfies (p : Sl) (h x y : ℝ) : Prop :=
  Inside p.l x ∧ Inside p.r y ∧ ∃ d, Inside p.d d ∧ StepSlope h x y d

def kZero : B := rat 0 1
def kOne : B := rat 1 1
def ofConst (a : B) : Sl := ⟨a,a,kZero⟩
def ofStep (a : B) : Sl := ⟨kZero,a,kOne⟩
def sadd (a b : Sl) : Sl := ⟨add a.l b.l,add a.r b.r,add a.d b.d⟩
def sneg (a : Sl) : Sl := ⟨neg a.l,neg a.r,neg a.d⟩
def ssub (a b : Sl) : Sl := sadd a (sneg b)
def smul (a b : Sl) : Sl :=
  ⟨mul a.l b.l,mul a.r b.r,
    cut (add (mul a.r b.d) (mul a.d b.l)) (add (mul a.l b.d) (mul a.d b.r))⟩
def sinv (a : Sl) : Sl :=
  let l := div kOne a.l
  let r := div kOne a.r
  ⟨l,r,mul (mul (neg a.d) l) r⟩

theorem inside_zero : Inside kZero 0 := by
  simpa using contains_rat 0 1 (by decide)
theorem inside_one : Inside kOne 1 := by
  simpa using contains_rat 1 1 (by decide)

theorem ofConst_sound {B : B} {h a : ℝ} (ha : Inside B a) :
    Satisfies (ofConst B) h a a :=
  ⟨ha,ha,0,inside_zero,by simp [StepSlope]⟩
theorem ofStep_sound {B : B} {h : ℝ} (ha : Inside B h) :
    Satisfies (ofStep B) h 0 h :=
  ⟨inside_zero,ha,1,inside_one,by simp [StepSlope]⟩

theorem sadd_sound {a b : Sl} {h x y X Y : ℝ}
    (ha : Satisfies a h x y) (hb : Satisfies b h X Y) :
    Satisfies (sadd a b) h (x+X) (y+Y) := by
  obtain ⟨al,ar,d,ad,aslope⟩ := ha
  obtain ⟨bl,br,D,bd,bslope⟩ := hb
  exact ⟨add_sound al bl,add_sound ar br,d+D,add_sound ad bd,aslope.add bslope⟩
theorem sneg_sound {a : Sl} {h x y : ℝ} (ha : Satisfies a h x y) :
    Satisfies (sneg a) h (-x) (-y) := by
  obtain ⟨al,ar,d,ad,aslope⟩ := ha
  exact ⟨neg_sound al,neg_sound ar,-d,neg_sound ad,aslope.neg⟩
theorem ssub_sound {a b : Sl} {h x y X Y : ℝ}
    (ha : Satisfies a h x y) (hb : Satisfies b h X Y) :
    Satisfies (ssub a b) h (x-X) (y-Y) := by
  simpa [ssub,sub_eq_add_neg] using sadd_sound ha (sneg_sound hb)
theorem smul_sound {a b : Sl} {h x y X Y : ℝ}
    (ha : Satisfies a h x y) (hb : Satisfies b h X Y) :
    Satisfies (smul a b) h (x*X) (y*Y) := by
  obtain ⟨al,ar,d,ad,aslope⟩ := ha
  obtain ⟨bl,br,D,bd,bslope⟩ := hb
  have heq : y*D+d*X=x*D+d*Y := by
    unfold StepSlope at *
    linear_combination D*aslope-d*bslope
  refine ⟨mul_sound al bl,mul_sound ar br,y*D+d*X,cut_sound ?_ ?_,aslope.mul bslope⟩
  · exact add_sound (mul_sound ar bd) (mul_sound ad bl)
  · rw [heq]
    exact add_sound (mul_sound al bd) (mul_sound ad br)

theorem inside_positive {a : B} {x : ℝ}
    (ha : Inside a x) (h : 0 < a.lo) : 0 < x := by
  apply lt_of_lt_of_le _ ha.1
  exact div_pos (by exact_mod_cast h) qpos

theorem sinv_sound {a : Sl} {h x y : ℝ} (ha : Satisfies a h x y)
    (hl : 0 < a.l.lo) (hr : 0 < a.r.lo) :
    Satisfies (sinv a) h x⁻¹ y⁻¹ := by
  obtain ⟨al,ar,d,ad,aslope⟩ := ha
  have L := div_sound inside_one al hl
  have R := div_sound inside_one ar hr
  rw [one_div] at L R
  exact ⟨L,R,-d*x⁻¹*y⁻¹,mul_sound (mul_sound (neg_sound ad) L) R,
    aslope.inv (inside_positive al hl).ne' (inside_positive ar hr).ne'⟩

theorem step_upper {a : Sl} {h x y : ℝ} (hs : Satisfies a h x y) (hh : 0 ≤ h) :
    y-x ≤ h * val a.d.hi := by
  obtain ⟨_,_,d,hd,hs⟩ := hs
  unfold StepSlope at hs
  rw [hs]
  exact mul_le_mul_of_nonneg_left hd.2 hh

#print axioms smul_sound
#print axioms sinv_sound
#print axioms step_upper
end SharpIntervals
