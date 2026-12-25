import MathProofs.CorrelationGapBlockStabilityLarge04
import MathProofs.CorrelationGapBlockStabilityRate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability04
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rateB:ZP:=[293361216,280122192,100303320,15962184,952560,0]
def rateP:ZP:=[103460748,119727333,55360425,12784149,1474263,67914,0,0]
theorem rateB_eq:Bpoly=rateB:=by decide
theorem rateP_eq:Pstar=rateP:=by decide
theorem rate_positive:positive rateP=true:=by decide
theorem rate_plus:nonneg (add (rateAllowance rateP 11 3000) (rateError LP rateB rateP 1620 11))=true:=by decide
theorem rate_minus:nonneg (sub (rateAllowance rateP 11 3000) (rateError LP rateB rateP 1620 11))=true:=by decide
theorem scaled_rate (n:ℕ):|(n:ℝ)*(sharpK n/(L n:ℝ)^2-(1620:ℝ)/11)|≤3000:=by
  have H:=rate_from_coeff LP rateB rateP 1620 11 3000 (by decide) rate_positive rate_plus rate_minus n (by positivity)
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability04
