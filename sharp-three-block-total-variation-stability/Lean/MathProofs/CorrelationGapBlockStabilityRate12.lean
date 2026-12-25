import MathProofs.CorrelationGapBlockStabilityLarge12
import MathProofs.CorrelationGapBlockStabilityRate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability12
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rateB:ZP:=[153159300,172053504,72476892,13568688,952560,0]
def rateP:ZP:=[21093750,30656250,17797500,5159700,747054,43218,0,0]
theorem rateB_eq:Bpoly=rateB:=by decide
theorem rateP_eq:Pstar=rateP:=by decide
theorem rate_positive:positive rateP=true:=by decide
theorem rate_plus:nonneg (add (rateAllowance rateP 7 3000) (rateError LP rateB rateP 1620 7))=true:=by decide
theorem rate_minus:nonneg (sub (rateAllowance rateP 7 3000) (rateError LP rateB rateP 1620 7))=true:=by decide
theorem scaled_rate (n:ℕ):|(n:ℝ)*(sharpK n/(L n:ℝ)^2-(1620:ℝ)/7)|≤3000:=by
  have H:=rate_from_coeff LP rateB rateP 1620 7 3000 (by decide) rate_positive rate_plus rate_minus n (by positivity)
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability12
