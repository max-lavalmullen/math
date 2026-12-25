import MathProofs.CorrelationGapBlockStabilityRate
import Mathlib.Topology.MetricSpace.Pseudo.Defs
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open Filter
open scoped Topology
noncomputable section
theorem rate_implies_limit (f:ℕ→ℝ)(c:ℝ)(H:∀n:ℕ,|(n:ℝ)*(f n-c)|≤3000):
    Tendsto f atTop (𝓝 c):=by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt ((3000:ℝ)/ε)
  refine ⟨N,?_⟩
  intro n hn
  have E:(3000:ℝ)/ε < n:=lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hnε:(3000:ℝ)<(n:ℝ)*ε:=(div_lt_iff₀ hε).mp E
  have hn':0<(n:ℝ):=by
    by_contra! h
    have Z:=mul_nonpos_of_nonpos_of_nonneg h hε.le
    linarith
  have B:=H n
  rw [abs_mul,abs_of_nonneg hn'.le] at B
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt B hnε) hn'.le
#print axioms rate_implies_limit
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
