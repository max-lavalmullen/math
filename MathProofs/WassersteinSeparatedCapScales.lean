import MathProofs.WassersteinMovingGraphReverseHolder

/-! The test cap and the bulk cap can use distinct fixed multiples of
the target radius. This keeps the approximation's cutoff free to move
inside an enclosing physical cap without changing the normalization. -/
open Set Filter Metric MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem separated_cap_rellich_scale (n : ℕ) {r q : ℝ} (r0 : 0 < r) (q0 : 0 < q) :
    ((q*r)⁻¹)^3 * (q*r)^n = ((q⁻¹)^3*q^n)*((r⁻¹)^3*r^n) := by
  rw [mul_inv,mul_pow,mul_pow]
  ring

theorem normalized_projected_scale_with_fixed_enlargement (n : ℕ)
    {r q A S M w B σ : ℝ} (r0 : 0 < r) (q0 : 0 < q)
    (A0 : 0 ≤ A) (S0 : 0 ≤ S) (M0 : 0 ≤ M) (w0 : 0 ≤ w) (B0 : 0 ≤ B) (σ0 : 0 ≤ σ)
    (hB : B^2 ≤ A*((M*r^(2-(n:ℝ))*w)^2 * (((q*r)⁻¹)^3*(q*r)^n)))
    (hσ : σ ≤ S*r^((n:ℝ)-1)) :
    B*Real.sqrt σ ≤ (Real.sqrt ((A*((q⁻¹)^3*q^n))*S)*M)*w := by
  have L0 : 0 ≤ (q⁻¹)^3*q^n := by positivity
  have h := normalized_projected_scale_bound n r0 (mul_nonneg A0 L0) S0 M0 w0 B0 σ0 ?_ hσ
  · exact h
  · refine hB.trans_eq ?_
    rw [separated_cap_rellich_scale n r0 q0]
    ring

#print axioms normalized_projected_scale_with_fixed_enlargement
end
end WassersteinHarmonicMapUniqueness
