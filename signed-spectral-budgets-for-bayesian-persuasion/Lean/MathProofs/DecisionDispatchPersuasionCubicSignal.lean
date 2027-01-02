import MathProofs.DecisionDispatchPersuasionCubicEnvelope
namespace DecisionDispatch
noncomputable section
open Finset
/-- The supporting tangent charges the same amount to every signal with
a given mass and mean, regardless of the underlying state distribution. -/
theorem persuasion_cubic_signal_bound {I:Type} [Fintype I] (w x:I→ℝ)
    (d p r y:ℝ) (wn:∀ i,0≤w i) (xu:∀ i,x i≤p) (dn:0≤d)
    (H:d*(p+2*r)≤1)
    (M:∑ i,w i*x i=(∑ i,w i)*y):
    (∑ i,w i)*persuasionCubicTangent d r y ≤ ∑ i,w i*persuasionCubic d (x i):=by
  have L:=sum_le_sum (fun i (_:i∈univ)=>mul_le_mul_of_nonneg_left
    (persuasion_cubic_tangent_valid d p (x i) r dn (xu i) H) (wn i))
  have E:(∑ i,w i*persuasionCubicTangent d r (x i))=
      (∑ i,w i)*persuasionCubicTangent d r y:=by
    unfold persuasionCubicTangent
    simp_rw [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←mul_assoc,←sum_mul]
    have K:(∑ i,w i*(2*r-3*d*r^2)*x i)=(∑ i,w i*x i)*(2*r-3*d*r^2):=by
      rw [sum_mul];apply sum_congr rfl;intro i _;ring
    rw [K,M];ring
  rw [E] at L
  exact L
#print axioms persuasion_cubic_signal_bound
end
end DecisionDispatch
