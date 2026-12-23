import MathProofs.SequentialDyadicQuadrature

/-! Separate the two grid axes before evaluating exponentials. Only the
sums of the four bilinear phases need to be recovered at an individual node. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

namespace DyadicBox
/-- Binary exponentiation in the enclosing arithmetic. The explicit
fuel is the number of binary places to read and keeps reduction transparent. -/
def powFuel (X : DyadicBox) (n : ℕ) : ℕ → DyadicBox
  | 0 => integer 1
  | f+1 =>
    let Y := (X.mul X).powFuel (n/2) f
    if n%2=0 then Y else X.mul Y

theorem holds_powFuel {X : DyadicBox} {x : ℝ} (hx : X.Holds x) (n f : ℕ) (hn : n < 2^f) :
    (X.powFuel n f).Holds (x^n) := by
  induction f generalizing X x n with
  | zero =>
    have hN : n = 0 := by simpa using Nat.lt_one_iff.mp (by simpa using hn)
    subst n
    simpa [powFuel] using holds_integer 1
  | succ f ih =>
    have hn₂ : n/2 < 2^f := by
      rw [pow_succ] at hn
      omega
    have hY := ih (holds_mul hx hx) (n/2) hn₂
    have hY' : ((X.mul X).powFuel (n/2) f).Holds (x^(2*(n/2))) := by
      rw [pow_mul,pow_two]
      exact hY
    unfold powFuel
    split
    next h =>
      simpa only [show 2*(n/2) = n by omega] using hY'
    next h =>
      have H := holds_mul hx hY'
      rw [←pow_succ'] at H
      simpa only [show 2*(n/2)+1 = n by omega] using H
end DyadicBox

def nodeOffsetQ (p : Fin 10 × Bool) : ℚ :=
  (1+(if p.2 then positivePanelNodeQ p.1 else -positivePanelNodeQ p.1))/2

theorem quadNodeQ_as_offset (b : ℚ) (n : ℕ) (p : QNode n) :
    quadNodeQ 0 b n p = (b/n)*((p.1:ℕ)+nodeOffsetQ p.2) := by
  simp only [quadNodeQ,nodeOffsetQ,sub_zero,zero_add]
  ring

theorem quadNode_real_as_offset (b : ℚ) (n : ℕ) (p : QNode n) :
    compositeNode 0 b n p = ((b:ℝ)/(n:ℝ))*((p.1:ℕ)+(nodeOffsetQ p.2:ℚ)) := by
  have h := congrArg (fun r : ℚ ↦ (r:ℝ)) (quadNodeQ_as_offset b n p)
  push_cast at h
  simpa [quadNodeQ_cast] using h

theorem exp_bilinear_phase (c α β : ℝ) (j k : ℕ) :
    Real.exp (c*((j:ℝ)+α)*((k:ℝ)+β)) =
      (Real.exp (c*j))^k * (Real.exp (c*β))^j *
        (Real.exp (c*α))^k * Real.exp (c*α*β) := by
  have h : c*((j:ℝ)+α)*((k:ℝ)+β) = (k:ℝ)*(c*j)+(j:ℝ)*(c*β)+(k:ℝ)*(c*α)+c*α*β := by ring
  rw [h,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul]

theorem exp_actual_grid_phase (c : ℝ) (p : TimeNode) (q : ObsNode) :
    Real.exp (c*compositeNode 0 1 112 p*compositeNode 0 14 128 q) =
      let v := (14:ℝ)*c/(112*128)
      let α := (nodeOffsetQ p.2 : ℝ)
      let β := (nodeOffsetQ q.2 : ℝ)
      (Real.exp (v*(p.1:ℕ)))^(q.1:ℕ) * (Real.exp (v*β))^(p.1:ℕ) *
        (Real.exp (v*α))^(q.1:ℕ) * Real.exp (v*α*β) := by
  have hp := quadNode_real_as_offset 1 112 p
  have hq := quadNode_real_as_offset 14 128 q
  norm_num at hp hq
  rw [hp,hq]
  have h := exp_bilinear_phase ((14:ℝ)*c/(112*128)) (nodeOffsetQ p.2) (nodeOffsetQ q.2) p.1 q.1
  convert h using 2 <;> ring

theorem phi_factor_grid (a u z : ℝ) :
    phi (z-a*u) = phi z * Real.exp (-(a*u)^2/2) * Real.exp (a*u*z) ∧
    phi (z+a*u) = phi z * Real.exp (-(a*u)^2/2) * Real.exp (-(a*u*z)) := by
  constructor
  · unfold phi
    rw [show -(z-a*u)^2/2 = -z^2/2 + -(a*u)^2/2 + a*u*z by ring,Real.exp_add,Real.exp_add]
    ring
  · unfold phi
    rw [show -(z+a*u)^2/2 = -z^2/2 + -(a*u)^2/2 + -(a*u*z) by ring,Real.exp_add,Real.exp_add]
    ring

def expFactorBox (E₁ E₂ E₃ E₄ : DyadicBox) (j k : ℕ) : DyadicBox :=
  (((E₁.powFuel k 7).mul (E₂.powFuel j 7)).mul (E₃.powFuel k 7)).mul E₄

theorem holds_expFactorBox (c α β : ℝ) {j k : ℕ} (hj : j < 128) (hk : k < 128)
    {E₁ E₂ E₃ E₄ : DyadicBox}
    (h₁ : E₁.Holds (Real.exp (c*j))) (h₂ : E₂.Holds (Real.exp (c*β)))
    (h₃ : E₃.Holds (Real.exp (c*α))) (h₄ : E₄.Holds (Real.exp (c*α*β))) :
    (expFactorBox E₁ E₂ E₃ E₄ j k).Holds (Real.exp (c*((j:ℝ)+α)*((k:ℝ)+β))) := by
  rw [exp_bilinear_phase]
  exact holds_mul (holds_mul (holds_mul (holds_powFuel h₁ k 7 hk)
    (holds_powFuel h₂ j 7 hj)) (holds_powFuel h₃ k 7 hk)) h₄

#print axioms exp_actual_grid_phase
#print axioms phi_factor_grid
#print axioms holds_expFactorBox
end MathProofs.SequentialRobustLearning
