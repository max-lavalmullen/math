import MathProofs.OrderValueSharpGlobal.Core.SharpSlopes
import MathProofs.OrderValueSharpGlobal.Core.SecantSlope

namespace SharpIntervals
open OrderValue
structure DBand where
  v : B
  d : B

def DGood (a : DBand) (h x y : ℝ) : Prop :=
  Inside a.v x ∧ Inside a.v y ∧ ∃ q, Inside a.d q ∧ y-x=h*q

def dconst (a : B) : DBand := ⟨a,kZero⟩
def dvar (a : B) : DBand := ⟨a,kOne⟩
def dadd (a b : DBand) : DBand := ⟨add a.v b.v,add a.d b.d⟩
def dneg (a : DBand) : DBand := ⟨neg a.v,neg a.d⟩
def dsub (a b : DBand) : DBand := dadd a (dneg b)
def dmul (a b : DBand) : DBand :=
  ⟨mul a.v b.v,add (mul a.v b.d) (mul a.d b.v)⟩
def dinv (a : DBand) : DBand :=
  let v := div kOne a.v
  ⟨v,mul (mul (neg a.d) v) v⟩
def ddiv (a b : DBand) : DBand := dmul a (dinv b)
def hullBox (a b : B) : B := ⟨min a.lo b.lo,max a.hi b.hi⟩
def dsup (a b : DBand) : DBand :=
  if b.v.hi ≤ a.v.lo then a else
  if a.v.hi ≤ b.v.lo then b else
    ⟨sup a.v b.v,hullBox a.d b.d⟩
def dinf (a b : DBand) : DBand :=
  if a.v.hi ≤ b.v.lo then a else
  if b.v.hi ≤ a.v.lo then b else
    ⟨inf a.v b.v,hullBox a.d b.d⟩
def dabs (a : DBand) : DBand := dsup a (dneg a)

theorem dconst_good {a : B} {h x : ℝ} (p : Inside a x) : DGood (dconst a) h x x :=
  ⟨p,p,0,inside_zero,by simp⟩
theorem dvar_good {a : B} {h x y : ℝ} (p : Inside a x) (q : Inside a y) (r : y-x=h) :
    DGood (dvar a) h x y := ⟨p,q,1,inside_one,by simpa using r⟩
theorem dadd_good {a b : DBand} {h x y X Y : ℝ}
    (p : DGood a h x y) (q : DGood b h X Y) : DGood (dadd a b) h (x+X) (y+Y) := by
  obtain ⟨xl,yl,d,di,p⟩ := p
  obtain ⟨Xl,Yl,D,Di,q⟩ := q
  exact ⟨add_sound xl Xl,add_sound yl Yl,d+D,add_sound di Di,by linear_combination p+q⟩
theorem dneg_good {a : DBand} {h x y : ℝ}
    (p : DGood a h x y) : DGood (dneg a) h (-x) (-y) := by
  obtain ⟨xl,yl,d,di,p⟩ := p
  exact ⟨neg_sound xl,neg_sound yl,-d,neg_sound di,by linear_combination -p⟩
theorem dsub_good {a b : DBand} {h x y X Y : ℝ}
    (p : DGood a h x y) (q : DGood b h X Y) : DGood (dsub a b) h (x-X) (y-Y) := by
  simpa only [dsub,sub_eq_add_neg] using dadd_good p (dneg_good q)
theorem dmul_good {a b : DBand} {h x y X Y : ℝ}
    (p : DGood a h x y) (q : DGood b h X Y) : DGood (dmul a b) h (x*X) (y*Y) := by
  obtain ⟨xl,yl,d,di,p⟩ := p
  obtain ⟨Xl,Yl,D,Di,q⟩ := q
  exact ⟨mul_sound xl Xl,mul_sound yl Yl,y*D+d*X,add_sound (mul_sound yl Di) (mul_sound di Xl),
    by linear_combination X*p+y*q⟩
theorem dinv_good {a : DBand} {h x y : ℝ} (p : DGood a h x y) (hp : 0<a.v.lo) :
    DGood (dinv a) h x⁻¹ y⁻¹ := by
  obtain ⟨xl,yl,d,di,p⟩ := p
  have l := div_sound inside_one xl hp
  have r := div_sound inside_one yl hp
  rw [one_div] at l r
  have s : StepSlope h x y d := p
  exact ⟨l,r,-d*x⁻¹*y⁻¹,mul_sound (mul_sound (neg_sound di) l) r,
    s.inv (inside_positive xl hp).ne' (inside_positive yl hp).ne'⟩
theorem ddiv_good {a b : DBand} {h x y X Y : ℝ}
    (p : DGood a h x y) (q : DGood b h X Y) (hp : 0<b.v.lo) :
    DGood (ddiv a b) h (x/X) (y/Y) := by
  simpa only [ddiv,div_eq_mul_inv] using dmul_good p (dinv_good q hp)
theorem hull_inside {a b : B} {x y z : ℝ} (p : Inside a x) (q : Inside b y)
    (lo : min x y≤z) (hi : z≤max x y) : Inside (hullBox a b) z := by
  constructor
  · simp only [hullBox,val_min]
    exact (min_le_min p.1 q.1).trans lo
  · simp only [hullBox,val_max]
    exact hi.trans (max_le_max p.2 q.2)
theorem dmax_hull_good {a b : DBand} {h x y X Y : ℝ}
    (p : DGood a h x y) (q : DGood b h X Y) :
    DGood ⟨sup a.v b.v,hullBox a.d b.d⟩ h (max x X) (max y Y) := by
  obtain ⟨xl,yl,d,di,p⟩ := p
  obtain ⟨Xl,Yl,D,Di,q⟩ := q
  obtain ⟨v,lo,hi,r⟩ := secant_max p q
  exact ⟨sup_sound xl Xl,sup_sound yl Yl,v,hull_inside di Di lo hi,r⟩
theorem dmin_hull_good {a b : DBand} {h x y X Y : ℝ}
    (p : DGood a h x y) (q : DGood b h X Y) :
    DGood ⟨inf a.v b.v,hullBox a.d b.d⟩ h (min x X) (min y Y) := by
  obtain ⟨xl,yl,d,di,p⟩ := p
  obtain ⟨Xl,Yl,D,Di,q⟩ := q
  obtain ⟨v,lo,hi,r⟩ := secant_min p q
  exact ⟨inf_sound xl Xl,inf_sound yl Yl,v,hull_inside di Di lo hi,r⟩
theorem dsup_good {a b : DBand} {h x y X Y : ℝ}
    (p : DGood a h x y) (q : DGood b h X Y) :
    DGood (dsup a b) h (max x X) (max y Y) := by
  unfold dsup
  split
  next r =>
    rw [max_eq_left (q.1.2.trans ((val_mon r).trans p.1.1)),
      max_eq_left (q.2.1.2.trans ((val_mon r).trans p.2.1.1))]
    exact p
  next _ =>
    split
    next r =>
      rw [max_eq_right (p.1.2.trans ((val_mon r).trans q.1.1)),
        max_eq_right (p.2.1.2.trans ((val_mon r).trans q.2.1.1))]
      exact q
    next _ => exact dmax_hull_good p q
theorem dinf_good {a b : DBand} {h x y X Y : ℝ}
    (p : DGood a h x y) (q : DGood b h X Y) :
    DGood (dinf a b) h (min x X) (min y Y) := by
  unfold dinf
  split
  next r =>
    rw [min_eq_left (p.1.2.trans ((val_mon r).trans q.1.1)),
      min_eq_left (p.2.1.2.trans ((val_mon r).trans q.2.1.1))]
    exact p
  next _ =>
    split
    next r =>
      rw [min_eq_right (q.1.2.trans ((val_mon r).trans p.1.1)),
        min_eq_right (q.2.1.2.trans ((val_mon r).trans p.2.1.1))]
      exact q
    next _ => exact dmin_hull_good p q
theorem dabs_good {a : DBand} {h x y : ℝ} (p : DGood a h x y) :
    DGood (dabs a) h |x| |y| := by
  simpa only [dabs,abs_eq_max_neg] using dsup_good p (dneg_good p)

/-- Centered enclosure step works for both signs of coordinate displacement. -/
theorem dstep_enclose {a : DBand} {H : B} {h x y : ℝ}
    (p : DGood a h x y) (q : Inside H h) : Inside (mul H a.d) (y-x) := by
  obtain ⟨_,_,d,di,p⟩ := p
  rw [p]
  exact mul_sound q di

#print axioms dsup_good
#print axioms dinf_good
#print axioms dstep_enclose
end SharpIntervals
