import MathProofs.CorrelationGapBlockCertificatePolynomial
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
noncomputable section
set_option maxHeartbeats 1500000

def rateError (L B P:ZP)(a b:ℤ):ZP:=
  mul variableP (sub (scale b (mul L B)) (scale (2*a) P))
def rateAllowance (P:ZP)(b M:ℤ):ZP:=scale (2*b*M) P
theorem rate_from_coeff (L B P:ZP)(a b M:ℤ)(hb:0<b)(hP:positive P=true)
    (H₁:nonneg (add (rateAllowance P b M) (rateError L B P a b))=true)
    (H₂:nonneg (sub (rateAllowance P b M) (rateError L B P a b))=true)
    (x:ℝ)(hx:0≤x):
    |x*(evaluate L x*evaluate B x/(2*evaluate P x)-(a:ℝ)/b)|≤M:=by
  have Pp:=evaluate_positive P x hx hP
  have bp:(0:ℝ)<b:=by exact_mod_cast hb
  have A:=evaluate_nonneg _ x hx H₁
  have C:=evaluate_nonneg _ x hx H₂
  unfold rateAllowance rateError at A C
  simp only [eval_add,eval_sub,eval_mul,eval_scale,eval_var] at A C
  push_cast at A C
  have H:x*(evaluate L x*evaluate B x/(2*evaluate P x)-(a:ℝ)/b)=
     x*((b:ℝ)*(evaluate L x*evaluate B x)-2*(a:ℝ)*evaluate P x)/(2*evaluate P x*b):=by
    field_simp [Pp.ne',bp.ne'] <;> ring <;> simp
  rw [H]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith only [A]
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith only [C]
#print axioms rate_from_coeff
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
