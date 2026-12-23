import MathProofs.OrderValueSharpGlobal.Core.MultiExpr

namespace SharpIntervals
theorem dval_const (a : B) : (dconst a).v=a := rfl
theorem dval_var (a : B) : (dvar a).v=a := rfl
theorem dval_add (a b : DBand) : (dadd a b).v=add a.v b.v := rfl
theorem dval_neg (a : DBand) : (dneg a).v=neg a.v := rfl
theorem dval_sub (a b : DBand) : (dsub a b).v=sub a.v b.v := rfl
theorem dval_mul (a b : DBand) : (dmul a b).v=mul a.v b.v := rfl
theorem dval_div (a b : DBand) : (ddiv a b).v=mul a.v (div kOne b.v) := rfl
-- Need ordered input boxes for the identity of a separated branch and pointwise sup/inf.
-- Instead preserve the same branch tests at the value level without requiring ordered boxes.
def vsup (a b : B) : B :=
  if b.hi≤a.lo then a else if a.hi≤b.lo then b else sup a b
def vinf (a b : B) : B :=
  if a.hi≤b.lo then a else if b.hi≤a.lo then b else inf a b
theorem dval_sup (a b : DBand) : (dsup a b).v=vsup a.v b.v := by
  by_cases h : b.v.hi≤a.v.lo <;> by_cases q : a.v.hi≤b.v.lo <;> simp [dsup,vsup,h,q]
theorem dval_inf (a b : DBand) : (dinf a b).v=vinf a.v b.v := by
  by_cases h : a.v.hi≤b.v.lo <;> by_cases q : b.v.hi≤a.v.lo <;> simp [dinf,vinf,h,q]
theorem dval_abs (a : DBand) : (dabs a).v=vsup a.v (neg a.v) := by
  simp only [dabs,dval_sup,dval_neg]

def fullGuard' (C : SixBox) : Prop :=
  centerDualGuards (dconst C.b) (dconst C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK)
instance (C : SixBox) : Decidable (fullGuard' C) := by unfold fullGuard'; infer_instance

def fastCenterGuard (C : SixBox) : Bool :=
  decide (centerDualGuards (dconst (centerMid C.b)) (dconst (centerMid C.ka))
    (dconst (centerMid C.kx)) (dconst (centerMid C.ky))
    (dconst (centerMid C.kz)) (dconst (centerMid C.kp)) (dconst centerK)) &&
  decide (fullGuard' C)

set_option maxHeartbeats 20000000 in
theorem guard_axis1 (C : SixBox) :
    centerDualGuards (dvar C.b) (dconst C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK) = fullGuard' C := by
  simp only [fullGuard',centerDualGuards,dval_const,dval_var,dval_add,dval_neg,dval_sub,dval_mul,dval_div,dval_sup,dval_inf,dval_abs]

set_option maxHeartbeats 20000000 in
theorem guard_axis2 (C : SixBox) :
    centerDualGuards (dconst C.b) (dvar C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK) = fullGuard' C := by
  simp only [fullGuard',centerDualGuards,dval_const,dval_var,dval_add,dval_neg,dval_sub,dval_mul,dval_div,dval_sup,dval_inf,dval_abs]

set_option maxHeartbeats 20000000 in
theorem guard_axis3 (C : SixBox) :
    centerDualGuards (dconst C.b) (dconst C.ka) (dvar C.kx) (dconst C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK) = fullGuard' C := by
  simp only [fullGuard',centerDualGuards,dval_const,dval_var,dval_add,dval_neg,dval_sub,dval_mul,dval_div,dval_sup,dval_inf,dval_abs]

set_option maxHeartbeats 20000000 in
theorem guard_axis4 (C : SixBox) :
    centerDualGuards (dconst C.b) (dconst C.ka) (dconst C.kx) (dvar C.ky) (dconst C.kz) (dconst C.kp) (dconst centerK) = fullGuard' C := by
  simp only [fullGuard',centerDualGuards,dval_const,dval_var,dval_add,dval_neg,dval_sub,dval_mul,dval_div,dval_sup,dval_inf,dval_abs]

set_option maxHeartbeats 20000000 in
theorem guard_axis5 (C : SixBox) :
    centerDualGuards (dconst C.b) (dconst C.ka) (dconst C.kx) (dconst C.ky) (dvar C.kz) (dconst C.kp) (dconst centerK) = fullGuard' C := by
  simp only [fullGuard',centerDualGuards,dval_const,dval_var,dval_add,dval_neg,dval_sub,dval_mul,dval_div,dval_sup,dval_inf,dval_abs]

set_option maxHeartbeats 20000000 in
theorem guard_axis6 (C : SixBox) :
    centerDualGuards (dconst C.b) (dconst C.ka) (dconst C.kx) (dconst C.ky) (dconst C.kz) (dvar C.kp) (dconst centerK) = fullGuard' C := by
  simp only [fullGuard',centerDualGuards,dval_const,dval_var,dval_add,dval_neg,dval_sub,dval_mul,dval_div,dval_sup,dval_inf,dval_abs]

theorem fastCenterGuard_eq (C : SixBox) : fastCenterGuard C = centerGuard C := by
  simp only [fastCenterGuard,centerGuard,guard_axis1,guard_axis2,guard_axis3,guard_axis4,guard_axis5,guard_axis6]
  simp

def fastMultiCheck (C : SixBox) : Bool := fastCenterGuard C && decide ((multiMargin C).hi ≤ 0)
theorem fastMultiCheck_eq (C : SixBox) : fastMultiCheck C = centerCheck C := by
  simp only [fastMultiCheck,centerCheck,fastCenterGuard_eq,multiMargin_eq]

#print axioms fastCenterGuard_eq
#print axioms fastMultiCheck_eq
end SharpIntervals
