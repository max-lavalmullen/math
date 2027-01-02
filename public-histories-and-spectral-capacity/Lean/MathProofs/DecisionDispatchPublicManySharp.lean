import MathProofs.DecisionDispatchPublicManyConcentration
namespace DecisionDispatch
open Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P] [Nonempty P]
theorem public_many_fair_balanced_sharp (B M a:ℝ) (Bn:0≤B) (Mn:0≤M) (ap:0<a) (au:a≤1/2)
    (s:ℕ) (z₀:P→Bool) (odd:Bool):
    (∃ x:(P→Bool)→ℝ×ℝ,(∀ z,x z∈persuasionJoint (1/2) (1-1/2) (2*s)
      (publicManyBalancedMass (fun z=>if z=z₀ then M else 0) z) (publicManyBalancedMean a z))∧
      publicManyRegionClosed (1/2) B odd x) ↔
    M≤(if odd then (2:ℝ)^(Fintype.card P-1) else (2:ℝ)^(Fintype.card P))*B/a^(2*s):=by
  rw [public_many_balanced_cost (P:=P) (1/2) a s _ (fun z=>by split <;> simp [Mn]) ap.le au (by linarith)]
  have E:(fun z:P→Bool=>( (0:ℝ),(if z=z₀ then M else 0)*a^(2*s)))=
      (fun z:P→Bool=>( (0:ℝ),if z=z₀ then M*a^(2*s) else 0)):=by funext z;simp [ite_mul]
  rw [E,public_many_fair_concentration B _ Bn (mul_nonneg Mn (by positivity))]
  exact (le_div_iff₀ (pow_pos ap _)).symm
#print axioms public_many_fair_balanced_sharp
end
end DecisionDispatch
