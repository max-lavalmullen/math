import MathProofs.DecisionDispatchKrawtchoukScaled
import MathProofs.DecisionDispatchOperationalDecay
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem iid_magnitude_fourth : iidMagnitudeMoment 4 J=
    (Fintype.card J:ℝ)^2+4*(Nat.choose (Fintype.card J) 2:ℝ):=by
  let n:ℝ:=Fintype.card J
  have H(x:J→Bool):factMagnitude x^2=2*levelWalsh 2 x+n:=by
    have E:=level_walsh_recurrence 0 x (Nat.zero_le _)
    rw [level_walsh_one,level_walsh_zero] at E
    unfold factMagnitude
    rw [sq_abs]
    push_cast at E
    dsimp [n]
    nlinarith
  have Z:=iid_magnitude_second (J:=J)
  unfold iidMagnitudeMoment at Z
  have M:momentsUniform uniformFacts (fun (x:J→Bool) i=>x i) 4:=by
    intro S hn _
    exact walsh_uniform_zero _ hn
  have Q:=level_walsh_norm (J:=J) uniformFacts (fun (x:J→Bool) i=>x i) 4 2 uniform_facts_sum M (by decide)
  have E:(∑ x:J→Bool,uniformFacts x*levelWalsh 2 x)=0:=by
    unfold levelWalsh
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro S hS
    exact walsh_uniform_zero S (by
      have K: S.card=2:=(mem_powersetCard.mp hS).2
      exact card_pos.mp (by omega))
  unfold iidMagnitudeMoment
  calc
    _=∑ x:J→Bool,uniformFacts x*(2*levelWalsh 2 x+n)^2:=by
      apply sum_congr rfl;intro x _
      rw [←H];ring
    _=n^2+4*(Nat.choose (Fintype.card J) 2:ℝ):=by
      have G(x:J→Bool):uniformFacts x*(2*levelWalsh 2 x+n)^2=
        4*(uniformFacts x*(levelWalsh 2 x)^2)+4*n*(uniformFacts x*levelWalsh 2 x)+n^2*uniformFacts x:=by ring
      simp_rw [G,sum_add_distrib,←mul_sum,Q,E,uniform_facts_sum]
      ring
/-- Exact interpolation weights for residual zeroth, first and second moments.
This supplies a positive three-node residual law whenever the three Lagrange
expectations are nonnegative, including perturbed lattice nodes. -/
def residualWeight (a b c m v:ℝ):ℝ :=
  (v-(b+c)*m+b*c)/((a-b)*(a-c))
theorem residual_three_node (a b c m v:ℝ) (ab:a<b) (bc:b<c):
    residualWeight a b c m v+residualWeight b a c m v+residualWeight c a b m v=1 ∧
    residualWeight a b c m v*a+residualWeight b a c m v*b+residualWeight c a b m v*c=m ∧
    residualWeight a b c m v*a^2+residualWeight b a c m v*b^2+residualWeight c a b m v*c^2=v:=by
  have A:a-b≠0:=by linarith
  have B:a-c≠0:=by linarith
  have C:b-a≠0:=by linarith
  have D:b-c≠0:=by linarith
  have E:c-a≠0:=by linarith
  have F:c-b≠0:=by linarith
  unfold residualWeight
  constructor
  · field_simp;ring
  · constructor <;> field_simp <;> ring
theorem residual_positive_at_target (δ:ℝ) (h:0<δ) (h1:δ<1):
    0<residualWeight 0 1 2 1 (1+δ) ∧
    0<residualWeight 1 0 2 1 (1+δ) ∧
    0<residualWeight 2 0 1 1 (1+δ):=by
  unfold residualWeight
  norm_num
  constructor
  · linarith
  · constructor <;> linarith
#print axioms iid_magnitude_fourth
#print axioms residual_three_node
#print axioms residual_positive_at_target
end
end DecisionDispatch
