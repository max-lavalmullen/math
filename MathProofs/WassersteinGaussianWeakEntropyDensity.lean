import MathProofs.WassersteinGaussianWeakDensity
import MathProofs.WassersteinWeakEntropyChain

/-! Actual local source chain rule for the entropy density of a
variable-time Gaussian convolution. The old kernel need not be AC;
strict positivity is obtained from the positive heat-time slice. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceDensity_agrees {d q : ℕ} {τ : Coord d → ℝ}
    {κ : Kernel (Coord d) (Coord q)} (x : Coord d) (z : Coord q) (h : 0 ≤ τ x) :
    gaussianSourceDensity τ κ x z = ∫ y, gaussianHeatDensity (Real.toNNReal (τ x)) (y,z) ∂κ x := by
  unfold gaussianSourceDensity
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    change gaussianRealHeatKernel (τ x) y z = gaussianHeatDensity (Real.toNNReal (τ x)) (y,z)
    rw [← gaussianRealHeatKernel_agrees,Real.coe_toNNReal _ h]

theorem gaussianSourceEntropyDensity_weakDerivative {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hK : IsCompact (closure U))
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {τ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hτa : ∀ x ∈ closure U, a ≤ τ x) (hτb : ∀ x ∈ closure U, τ x ≤ b)
    (hDsq : ∀ y ∈ D, heatNormSq y ≤ R) (i : Fin d) (z : Coord q) :
    weakDirectionalDerivative volume U (Pi.single i 1)
      (U.indicator (fun x ↦ let r := gaussianSourceDensity τ κ x z; r*Real.log r))
      (U.indicator (fun x ↦ (1+Real.log (gaussianSourceDensity τ κ x z)) *
        gaussianSourceDensityDeriv τ κ v i x z)) := by
  let L := heatNormalizingConstant q b*Real.exp (-(2*(heatNormSq z+R))/(4*a))
  let H := heatNormalizingConstant q a*Real.exp (-(heatNormSq z/2-R)/(4*b))
  have hb := ha.trans_le hab
  have LP : 0 < L := by
    dsimp [L,heatNormalizingConstant]
    have := Real.pi_pos
    positivity
  let g (x : Coord d) := U.indicator (fun x ↦ gaussianSourceDensity τ κ x z) x + Uᶜ.indicator (fun _ ↦ L) x
  let V := U.indicator (fun x ↦ gaussianSourceDensityDeriv τ κ v i x z)
  have hτp (x) (hx : x ∈ closure U) : 0 < τ x := ha.trans_le (hτa x hx)
  obtain ⟨Ig,IV,W⟩ := gaussianSourceDensity_weakDerivative hΩ hU.measurableSet hUΩ hK
    hv hD hκ hτ hτp i z L
  have li : LocallyIntegrable g volume :=
    Ig.locallyIntegrable.add ((locallyIntegrable_const L).indicator hU.measurableSet.compl)
  have hd : ∀ᵐ x ∂volume, x ∈ Ω → κ x Dᶜ = 0 :=
    (ae_restrict_iff' hΩ).mp hκ
  have Gb : ∀ᵐ x ∂volume, g x ∈ Icc L (max L H) := by
    filter_upwards [hd] with x hx
    by_cases h : x ∈ U
    · have Ht := hτp x (subset_closure h)
      have hs₁ : a ≤ (Real.toNNReal (τ x) : ℝ) := by rw [Real.coe_toNNReal _ Ht.le]; exact hτa x (subset_closure h)
      have hs₂ : (Real.toNNReal (τ x) : ℝ) ≤ b := by rw [Real.coe_toNNReal _ Ht.le]; exact hτb x (subset_closure h)
      have hD' : ∀ᵐ y ∂κ x, y ∈ D := ae_iff.mpr (hx (hUΩ h))
      have hh := gaussian_heat_uniform_tail_mixture ha hs₁ hs₂ (κ x) (hD'.mono hDsq) z
      rw [← gaussianSourceDensity_agrees x z Ht.le] at hh
      have hGX : g x = gaussianSourceDensity τ κ x z := by simp [g,h]
      rw [hGX]
      exact ⟨hh.1,hh.2.trans (le_max_right _ _)⟩
    · have hGX : g x = L := by simp [g,h]
      rw [hGX]
      exact ⟨le_rfl,le_max_left _ _⟩
  have M := weakDirectionalDerivative_entropy_Icc hU (Pi.single i 1) li IV W LP
    (le_max_left _ _) Gb
  intro ψ hψ hψC hψS
  have E₁ (x : Coord d) : U.indicator (fun x ↦ let r := gaussianSourceDensity τ κ x z; r*Real.log r) x *
      fderiv ℝ ψ x (Pi.single i 1) = g x*Real.log (g x)*fderiv ℝ ψ x (Pi.single i 1) := by
    by_cases h : x ∈ U
    · simp [g,h]
    · simp [fderiv_of_notMem_tsupport ℝ (fun hx ↦ h (hψS hx))]
  have E₂ (x : Coord d) :
      U.indicator (fun x ↦ (1+Real.log (gaussianSourceDensity τ κ x z))*
        gaussianSourceDensityDeriv τ κ v i x z) x * ψ x =
      (1+Real.log (g x))*V x*ψ x := by
    by_cases h : x ∈ U <;> simp [g,V,h]
  simp_rw [E₁,E₂]
  exact M ψ hψ hψC hψS

#print axioms gaussianSourceEntropyDensity_weakDerivative
end
end WassersteinHarmonicMapUniqueness
