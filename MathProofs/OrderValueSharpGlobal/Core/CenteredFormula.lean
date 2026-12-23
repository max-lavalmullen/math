import MathProofs.OrderValueSharpGlobal.Core.CenteredExpr
import MathProofs.OrderValueSharpGlobal.Core.DualRows
namespace SharpIntervals
open OrderValue
noncomputable section

theorem centerDualReal_eq (b ka kx ky kz kp k : ℝ) :
    let a := b*ka
    let x := a*kx
    let y := a*ky
    let z := a*kz
    let p := x+min (min (a*(1-kx)) (1-b)) (ka*kx*(1-b))*kp
    let s := (p-x)/(1-b)
    let t₂ := a-(p+z)/2
    let t₃ := a-(x+y)/2
    let α := k*(1-s)/2
    let H := fun u => hingeTop (b-y) t₂ (1-a) |z-p| u k
    let T := fun u => thirdTop (1-z) (1-b) t₃ (b-a) |y-x| u k b
    centerDualReal b ka kx ky kz kp k =
      max (H (α-s)+T (α+s)) (H (α+s)+T (α-s))-k*(2+a-p+t₂) := by
  dsimp only [centerDualReal,hingeTop,thirdTop]
  simp only [div_one,zero_add,add_zero,zero_mul]
  let a := b*ka
  let x := a*kx
  let y := a*ky
  let z := a*kz
  let dp := min (min (a*(1-kx)) (1-b)) (ka*kx*(1-b))*kp
  let p := x+dp
  have E1 : dp/(1-b)=(p-x)/(1-b) := by dsimp [p]; congr 1; ring
  have E2 : (a-p+a*(1-kz))*(1/2)=a-(p+z)/2 := by dsimp [z]; ring
  have E3 : (a+a*(1-ky)-x)*(1/2)=a-(x+y)/2 := by dsimp [y]; ring
  have E4 : b-a+a*(1-ky)=b-y := by dsimp [y]; ring
  have E5 : 1-b+(b-a)+a*(1-kz)=1-z := by dsimp [z]; ring
  -- Rewrite the shared subexpressions, not the individual hinge branches.
  rw [E1,E2,E3,E4,E5]
  simp only [div_eq_mul_inv,neg_mul,one_mul]
  rfl

theorem centerRealGuards_eq (b ka kx ky kz kp k : ℝ) :
    let a := b*ka
    let x := a*kx
    let y := a*ky
    let z := a*kz
    let p := x+min (min (a*(1-kx)) (1-b)) (ka*kx*(1-b))*kp
    centerRealGuards b ka kx ky kz kp k ↔
      0<1-b ∧ 0<1-a ∧ 0<b-a ∧ 0<a-(p+z)/2 ∧ 0<a-(x+y)/2 := by
  dsimp only [centerRealGuards]
  simp only [div_one]
  let a := b*ka
  let x := a*kx
  let y := a*ky
  let z := a*kz
  let p := x+min (min (a*(1-kx)) (1-b)) (ka*kx*(1-b))*kp
  rw [show (a-p+a*(1-kz))*(1/2)=a-(p+z)/2 by dsimp [z]; ring,
    show (a+a*(1-ky)-x)*(1/2)=a-(x+y)/2 by dsimp [y]; ring]

#print axioms centerRealGuards_eq
#print axioms centerDualReal_eq
end
end SharpIntervals
