import MathProofs.WassersteinWeakQuadraticQuotient
import MathProofs.WassersteinGaussianWeakEntropyDensity

/-! The actual (p_s^2/\rho_s) obeys the source weak chain rule for
the half of the first law relative to the total law. No density or
smoothness of the original laws is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceLabelSquare_weakDerivative {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hK : IsCompact (closure U))
    {κ η : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsMarkovKernel η]
    [IsFiniteMeasure (phaseMeasure Ω κ)] [IsFiniteMeasure (phaseMeasure Ω η)]
    {v w : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (hw : AdmissibleVelocity Ω η w)
    {D : Set (Coord q)} (hD : IsCompact D) (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    (hη : ∀ᵐ x ∂volume.restrict Ω, η x Dᶜ = 0)
    {R : ℝ} (hDsq : ∀ y ∈ D, heatNormSq y ≤ R)
    {s : ℝ} (hs : 0 < s) (i : Fin d) (z : Coord q) :
    let r (x : Coord d) := gaussianSourceDensity (fun _ ↦ s) κ x z
    let p (x : Coord d) := (1/2:ℝ)*gaussianSourceDensity (fun _ ↦ s) η x z
    let rd (x : Coord d) := gaussianSourceDensityDeriv (fun _ ↦ s) κ v i x z
    let pd (x : Coord d) := (1/2:ℝ)*gaussianSourceDensityDeriv (fun _ ↦ s) η w i x z
    weakDirectionalDerivative volume U (Pi.single i 1)
      (U.indicator (fun x ↦ (p x)^2/(r x)))
      (U.indicator (fun x ↦ 2*(p x/r x)*pd x-(p x/r x)^2*rd x)) := by
  intro r p rd pd
  let L := heatNormalizingConstant q s*Real.exp (-(2*(heatNormSq z+R))/(4*s))
  let H := heatNormalizingConstant q s*Real.exp (-(heatNormSq z/2-R)/(4*s))
  have LP : 0 < L := by
    dsimp [L,heatNormalizingConstant]
    have := Real.pi_pos
    positivity
  have H0 : 0 ≤ H := by
    dsimp [H,heatNormalizingConstant]
    have := Real.pi_pos
    positivity
  let r₀ (x : Coord d) := U.indicator r x+Uᶜ.indicator (fun _ ↦ L) x
  let p₀ := U.indicator p
  let r₁ := U.indicator rd
  let p₁ := U.indicator pd
  obtain ⟨IR,IR',WR⟩ := gaussianSourceDensity_weakDerivative hΩ hU.measurableSet hUΩ hK
    hv hD hκ (contDiff_const (c:=s)) (fun _ _ ↦ hs) i z L
  obtain ⟨IP,IP',WP⟩ := gaussianSourceDensity_weakDerivative hΩ hU.measurableSet hUΩ hK
    hw hD hη (contDiff_const (c:=s)) (fun _ _ ↦ hs) i z 0
  have rLI : LocallyIntegrable r₀ volume :=
    IR.locallyIntegrable.add ((locallyIntegrable_const L).indicator hU.measurableSet.compl)
  have rr : ∀ (x : Coord d) (hx : x ∈ U), r₀ x = r x := by intro x hx; simp [r₀,hx]
  have pp : ∀ (x : Coord d) (hx : x ∈ U), p₀ x = p x := by intro x hx; simp [p₀,hx]
  have pE (x : Coord d) :
      p₀ x = (1/2:ℝ)*U.indicator (fun t ↦ gaussianSourceDensity (fun _ ↦ s) η t z) x := by
    by_cases hx : x ∈ U <;> simp [p₀,p,hx]
  have pE' (x : Coord d) :
      p₁ x = (1/2:ℝ)*U.indicator (fun t ↦ gaussianSourceDensityDeriv (fun _ ↦ s) η w i t z) x := by
    by_cases hx : x ∈ U <;> simp [p₁,pd,hx]
  have pLI : LocallyIntegrable p₀ volume :=
    ((IP.const_mul (1/2:ℝ)).congr (Eventually.of_forall fun x ↦ (pE x).symm)).locallyIntegrable
  have pI : Integrable p₁ volume :=
    (IP'.const_mul (1/2:ℝ)).congr (Eventually.of_forall fun x ↦ (pE' x).symm)
  have pW : weakDirectionalDerivative volume U (Pi.single i 1) p₀ p₁ := by
    intro ψ hψ hψC hψS
    have e := WP ψ hψ hψC hψS
    simp only [indicator_zero,Pi.zero_apply,add_zero] at e
    simp_rw [pE,pE',mul_assoc,integral_const_mul]
    rw [e,mul_neg]
  have hsNN : (Real.toNNReal s:ℝ) = s := Real.coe_toNNReal _ hs.le
  have bound (x : Coord d) (μ : Measure (Coord q)) [IsProbabilityMeasure μ]
      (hb : ∀ᵐ y ∂μ, heatNormSq y ≤ R) :
      L ≤ (∫ y, gaussianHeatDensity (Real.toNNReal s) (y,z) ∂μ) ∧
      (∫ y, gaussianHeatDensity (Real.toNNReal s) (y,z) ∂μ) ≤ H := by
    apply gaussian_heat_uniform_tail_mixture hs
      (show s ≤ (Real.toNNReal s:ℝ) by rw [hsNN])
      (show (Real.toNNReal s:ℝ) ≤ s by rw [hsNN]) μ hb z
  have SSκ := (ae_restrict_iff' hΩ).mp hκ
  have SSη := (ae_restrict_iff' hΩ).mp hη
  have rB : ∀ᵐ x ∂volume, r₀ x ∈ Icc L (max L H) := by
    filter_upwards [SSκ] with x hx
    by_cases xu : x ∈ U
    · have T : ∀ᵐ y ∂κ x, y ∈ D := ae_iff.mpr (hx (hUΩ xu))
      have J := bound x (κ x) (T.mono hDsq)
      rw [← gaussianSourceDensity_agrees (τ:=fun _ ↦ s) x z hs.le] at J
      rw [rr x xu]
      exact ⟨J.1,J.2.trans (le_max_right _ _)⟩
    · have E : r₀ x = L := by simp [r₀,xu]
      rw [E]
      exact ⟨le_rfl,le_max_left _ _⟩
  have pB : ∀ᵐ x ∂volume, |p₀ x| ≤ (1/2:ℝ)*H := by
    filter_upwards [SSη] with x hx
    by_cases xu : x ∈ U
    · have T : ∀ᵐ y ∂η x, y ∈ D := ae_iff.mpr (hx (hUΩ xu))
      have J := bound x (η x) (T.mono hDsq)
      rw [← gaussianSourceDensity_agrees (τ:=fun _ ↦ s) x z hs.le] at J
      rw [pp x xu,abs_of_nonneg (mul_nonneg (by norm_num) (LP.le.trans J.1))]
      exact mul_le_mul_of_nonneg_left J.2 (by norm_num)
    · simp [p₀,xu,H0]
  have V := weakDirectionalDerivative_quadratic_quotient hU (Pi.single i 1)
    pLI rLI pI IR' pW WR (mul_nonneg (by norm_num) H0) LP (le_max_left _ _) pB rB
  intro ψ hψ hψC hψS
  have E (x : Coord d) : U.indicator (fun y ↦ (p y)^2/(r y)) x * fderiv ℝ ψ x (Pi.single i 1) =
      ((p₀ x)^2/(r₀ x))*fderiv ℝ ψ x (Pi.single i 1) := by
    by_cases hx : x ∈ U <;> simp [p₀,r₀,hx]
  have F (x : Coord d) : U.indicator (fun y ↦ 2*(p y/r y)*pd y-(p y/r y)^2*rd y) x * ψ x =
      (2*(p₀ x/r₀ x)*p₁ x-(p₀ x/r₀ x)^2*r₁ x)*ψ x := by
    by_cases hx : x ∈ U <;> simp [p₀,r₀,p₁,r₁,hx]
  simp_rw [E,F]
  exact V ψ hψ hψC hψS

#print axioms gaussianSourceLabelSquare_weakDerivative
end
end WassersteinHarmonicMapUniqueness
