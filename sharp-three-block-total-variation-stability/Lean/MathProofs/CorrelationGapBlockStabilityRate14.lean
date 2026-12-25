import MathProofs.CorrelationGapBlockStabilityLarge14
import MathProofs.CorrelationGapBlockStabilityRate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability14
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rateB:ZP:=[170841000,186745650,76546350,13944420,952560,0]
def rateP:ZP:=[113665420,153037235,82398657,22177113,2983659,160524,0,0]
theorem rateB_eq:Bpoly=rateB:=by decide
theorem rateP_eq:Pstar=rateP:=by decide
theorem rate_positive:positive rateP=true:=by decide
theorem rate_plus:nonneg (add (rateAllowance rateP 13 3000) (rateError LP rateB rateP 810 13))=true:=by decide
theorem rate_minus:nonneg (sub (rateAllowance rateP 13 3000) (rateError LP rateB rateP 810 13))=true:=by decide
theorem scaled_rate (n:ℕ):|(n:ℝ)*(sharpK n/(L n:ℝ)^2-(810:ℝ)/13)|≤3000:=by
  have H:=rate_from_coeff LP rateB rateP 810 13 3000 (by decide) rate_positive rate_plus rate_minus n (by positivity)
  rw [←rateB_eq,←rateP_eq,eval_L] at H
  have E:sharpK n/(L n:ℝ)^2=(L n:ℝ)*evaluate Bpoly n/(2*evaluate Pstar n):=by
    unfold sharpK
    have X:0<(L n:ℝ):=by unfold L;positivity
    have Y:0<evaluate Pstar n:=evaluate_positive _ _ (by positivity) winner_cost_positive
    field_simp [X.ne',Y.ne'] <;> ring
  rw [E]
  norm_num at H ⊢
  exact H
#print axioms scaled_rate
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability14
