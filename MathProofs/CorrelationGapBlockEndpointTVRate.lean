import MathProofs.CorrelationGapBlockRateLimit
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open Filter
open scoped Topology
noncomputable section

def tvRateError (A B:ZP)(a b:ℤ):ZP:=
  scale 3 (mul variableP (sub (scale b A) (scale a B)))
def tvRateAllowance (B:ZP)(b:ℤ):ZP:=scale b B

theorem tv_rate_from_coeff (A B:ZP)(a b:ℤ)(hb:0<b)(hB:positive B=true)
    (H₁:nonneg (add (tvRateAllowance B b) (tvRateError A B a b))=true)
    (H₂:nonneg (sub (tvRateAllowance B b) (tvRateError A B a b))=true)
    (x:ℝ)(hx:0≤x):
    |x*(evaluate A x/evaluate B x-(a:ℝ)/b)|≤1/3:=by
  have Bp:=evaluate_positive B x hx hB
  have bp:(0:ℝ)<b:=by exact_mod_cast hb
  have U:=evaluate_nonneg _ x hx H₁
  have V:=evaluate_nonneg _ x hx H₂
  unfold tvRateAllowance tvRateError at U V
  simp only [eval_add,eval_sub,eval_mul,eval_scale,eval_var] at U V
  push_cast at U V
  have H:x*(evaluate A x/evaluate B x-(a:ℝ)/b)=
     x*((b:ℝ)*evaluate A x-(a:ℝ)*evaluate B x)/(evaluate B x*b):=by
    field_simp [Bp.ne',bp.ne'] <;> ring <;> simp
  rw [H]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith only [U]
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith only [V]

theorem tv_rate_implies_limit (f:ℕ→ℝ)(c:ℝ)(H:∀n:ℕ,|(n:ℝ)*(f n-c)|≤1/3):
    Tendsto f atTop (𝓝 c):=by
  apply rate_implies_limit
  intro n
  exact (H n).trans (by norm_num)
#print axioms tv_rate_from_coeff
#print axioms tv_rate_implies_limit
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
