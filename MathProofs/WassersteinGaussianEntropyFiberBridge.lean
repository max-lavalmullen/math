import MathProofs.WassersteinGaussianEntropyTailBridge
import MathProofs.WassersteinWeakDerivativeFubini

/-! The entropy derivative's uniform majorant passes from the latent
phase integrand to the convolved density coefficient. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceEntropyDensity_fiber_envelope {d q : ℕ} {a b R T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    ∃ P : Coord q → ℝ, Integrable P volume ∧ (∀ z, 0 ≤ P z) ∧
      ∀ {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
        {v : Fin d → Phase d q → Coord q} {τ : Coord d → ℝ}
        (i : Fin d) (x : Coord d), a ≤ τ x → τ x ≤ b →
        |fderiv ℝ τ x (Pi.single i 1)| ≤ T →
        (∀ᵐ y ∂κ x, heatNormSq y ≤ R) →
        (∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x)) →
        ∀ z, |(1+Real.log (gaussianSourceDensity τ κ x z))*gaussianSourceDensityDeriv τ κ v i x z| ≤
          P z*(∫ y, 1+∑ j, |v i (x,y) j| ∂κ x) := by
  obtain ⟨P,iP,hP,B⟩ := gaussian_entropy_source_envelope (q:=q) ha hab hR hT
  refine ⟨P,iP,hP,?_⟩
  intro κ _ v τ i x hxa hxb hc hu iV z
  let s := Real.toNNReal (τ x)
  let F (y : Coord q) := 1+∑ j, |v i (x,y) j|
  have hp : 0 < τ x := ha.trans_le hxa
  have eqs : (s:ℝ) = τ x := Real.coe_toNNReal _ hp.le
  have iF : Integrable F (κ x) :=
    (integrable_const 1).add (integrable_finset_sum Finset.univ fun j _ ↦ (iV j).abs)
  unfold gaussianSourceDensityDeriv
  rw [← integral_const_mul]
  have K := norm_integral_le_of_norm_le (iF.const_mul (P z)) (μ:=κ x)
    (f:=fun y ↦ (1+Real.log (gaussianSourceDensity τ κ x z))*
      (gaussianRealHeatKernel (τ x) y z *
        ((fderiv ℝ τ x (Pi.single i 1))*gaussianKernelTimeFactor (τ x) y z+
          gaussianKernelLatentFactor (τ x) y z (v i (x,y)))))
    (by
      filter_upwards [hu] with y hy
      have h := B s (eqs.symm ▸ hxa) (eqs.symm ▸ hxb) (κ x) hu z y (v i (x,y))
        (fderiv ℝ τ x (Pi.single i 1)) hy hc
      rw [← gaussianSourceDensity_agrees x z hp.le,eqs] at h
      simpa only [Real.norm_eq_abs,← mul_assoc,F] using h)
  simpa only [Real.norm_eq_abs,integral_const_mul,F] using K

#print axioms gaussianSourceEntropyDensity_fiber_envelope
end
end WassersteinHarmonicMapUniqueness
