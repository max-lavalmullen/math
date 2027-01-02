import Mathlib
namespace DecisionDispatch
open Finset
noncomputable section
variable {I:Type} [Fintype I]
/-- The exact cost of hiding residual signed spectral mass at an unused
endpoint. This converts odd-balance into a one-dimensional dual price. -/
def persuasionResidual (p q H:ℝ):ℝ:=max (H/p) (-H/q)

theorem persuasion_residual_lower (p q H:ℝ) (hp:0<p) (hq:0<q)
    (z t:I→ℝ) (zn:∀ i,0≤z i) (tl:∀ i,-p≤t i) (tu:∀ i,t i≤q)
    (bal:∑ i,z i*t i=-H):
    persuasionResidual p q H≤∑ i,z i:=by
  have L:∑ i,z i*(-p)≤∑ i,z i*t i:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (tl i) (zn i)
  have U:∑ i,z i*t i≤∑ i,z i*q:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (tu i) (zn i)
  rw [←sum_mul,bal] at L
  rw [←sum_mul,bal] at U
  unfold persuasionResidual
  exact max_le ((div_le_iff₀ hp).2 (by linarith)) ((div_le_iff₀ hq).2 U)

theorem persuasion_residual_attained (p q H:ℝ) (hp:0<p) (hq:0<q):
    ∃ w t:ℝ,0≤w ∧ -p≤t ∧ t≤q ∧ w*t=-H ∧ w=persuasionResidual p q H:=by
  by_cases h:0≤H
  · refine ⟨H/p,-p,div_nonneg h hp.le,le_rfl,by linarith,?_,?_⟩
    · field_simp [ne_of_gt hp] <;> ring
    · unfold persuasionResidual
      rw [max_eq_left ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hq.le).trans (div_nonneg h hp.le))]
  · have h':H≤0:=le_of_lt (lt_of_not_ge h)
    refine ⟨-H/q,q,div_nonneg (neg_nonneg.mpr h') hq.le,by linarith,le_rfl,?_,?_⟩
    · field_simp [ne_of_gt hq]
    · unfold persuasionResidual
      rw [max_eq_right ((div_nonpos_of_nonpos_of_nonneg h' hp.le).trans (div_nonneg (neg_nonneg.mpr h') hq.le))]
theorem persuasion_residual_dual (p q H d:ℝ) (hp:0<p) (hq:0<q)
    (lo:-1/q≤d) (hi:d≤1/p):
    d*H≤persuasionResidual p q H:=by
  unfold persuasionResidual
  by_cases h:0≤H
  · have L:=mul_le_mul_of_nonneg_right hi h
    have E:(1/p)*H=H/p:=by ring
    rw [E] at L
    exact L.trans (le_max_left _ _)
  · have L:=mul_le_mul_of_nonpos_right lo (le_of_lt (lt_of_not_ge h))
    have E:(-1/q)*H=-H/q:=by ring
    rw [E] at L
    exact L.trans (le_max_right _ _)
theorem persuasion_residual_dual_attains (p q H:ℝ) (hp:0<p) (hq:0<q):
    ∃ d:ℝ,-1/q≤d ∧ d≤1/p ∧ d*H=persuasionResidual p q H:=by
  have P:0≤1/p:=by positivity
  have Q:-1/q≤0:=div_nonpos_of_nonpos_of_nonneg (by norm_num) hq.le
  by_cases h:0≤H
  · refine ⟨1/p,Q.trans P,le_rfl,?_⟩
    unfold persuasionResidual
    rw [max_eq_left ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hq.le).trans (div_nonneg h hp.le))]
    ring
  · have h':H≤0:=le_of_lt (lt_of_not_ge h)
    refine ⟨-1/q,le_rfl,Q.trans P,?_⟩
    unfold persuasionResidual
    rw [max_eq_right ((div_nonpos_of_nonpos_of_nonneg h' hp.le).trans (div_nonneg (neg_nonneg.mpr h') hq.le))]
    ring
#print axioms persuasion_residual_lower
#print axioms persuasion_residual_attained
#print axioms persuasion_residual_dual
#print axioms persuasion_residual_dual_attains
end
end DecisionDispatch
