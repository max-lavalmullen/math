import MathProofs.WassersteinGaussianWeakLabelSquare
import MathProofs.WassersteinGaussianSourceConstantL1
import MathProofs.WassersteinWeakLabelIntegrated
import MathProofs.WassersteinGaussianActualLabel

/-! For the actual label-square statistic, integrate the weak source
chain rule over all target coordinates. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceLabel_integral_weakDerivative {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hK : IsCompact (closure U))
    {μ ν : Kernel (Coord d) (Coord q)} [IsMarkovKernel μ] [IsMarkovKernel ν]
    [IsFiniteMeasure (phaseMeasure Ω (equalKernel μ ν))] [IsFiniteMeasure (phaseMeasure Ω μ)]
    {v : Fin d → Phase d q → Coord q} (hm : AdmissibleVelocity Ω (equalKernel μ ν) v)
    (hv : AdmissibleVelocity Ω μ v) {D : Set (Coord q)} (hD : IsCompact D)
    (hM : ∀ᵐ x ∂volume.restrict Ω, equalKernel μ ν x Dᶜ = 0)
    (hμ : ∀ᵐ x ∂volume.restrict Ω, μ x Dᶜ = 0)
    {R : ℝ} (hR : 0 ≤ R) (hDsq : ∀ y ∈ D, heatNormSq y ≤ R)
    {s : ℝ} (hs : 0 < s) (i : Fin d) (mv : Measurable (v i)) :
    let r (x : Coord d) (z : Coord q) := gaussianSourceDensity (fun _ ↦ s) (equalKernel μ ν) x z
    let p (x : Coord d) (z : Coord q) := (1/2:ℝ)*gaussianSourceDensity (fun _ ↦ s) μ x z
    let rd (x : Coord d) (z : Coord q) := gaussianSourceDensityDeriv (fun _ ↦ s) (equalKernel μ ν) v i x z
    let pd (x : Coord d) (z : Coord q) := (1/2:ℝ)*gaussianSourceDensityDeriv (fun _ ↦ s) μ v i x z
    weakDirectionalDerivative volume U (Pi.single i 1)
      (fun x ↦ ∫ z,U.indicator (fun x ↦ (p x z)^2/(r x z)) x)
      (fun x ↦ ∫ z,U.indicator (fun x ↦ 2*(p x z/r x z)*pd x z-(p x z/r x z)^2*rd x z) x) := by
  intro r p rd pd
  let R₀ (x : Coord d) (z : Coord q) := U.indicator (fun x ↦ r x z) x
  let P₀ (x : Coord d) (z : Coord q) := U.indicator (fun x ↦ p x z) x
  let R₁ (x : Coord d) (z : Coord q) := U.indicator (fun x ↦ rd x z) x
  let P₁ (x : Coord d) (z : Coord q) := U.indicator (fun x ↦ pd x z) x
  let J := (volume : Measure (Coord d)).prod (volume : Measure (Coord q))
  obtain ⟨iR,iR'⟩ := gaussianSource_constant_jointL1 hΩ hU.measurableSet hUΩ hK hm hM hR hDsq hs i mv
  obtain ⟨iP,iP'⟩ := gaussianSource_constant_jointL1 hΩ hU.measurableSet hUΩ hK hv hμ hR hDsq hs i mv
  have aP : Integrable (Function.uncurry P₀) J := by
    apply (iP.const_mul (1/2:ℝ)).congr
    exact Eventually.of_forall fun y ↦ by by_cases hy : y.1∈U <;> simp [P₀,p,Function.uncurry,hy]
  have aP' : Integrable (Function.uncurry P₁) J := by
    apply (iP'.const_mul (1/2:ℝ)).congr
    exact Eventually.of_forall fun y ↦ by by_cases hy : y.1∈U <;> simp [P₁,pd,Function.uncurry,hy]
  have mI {A : Coord d → Coord q → ℝ} (ma : Measurable (Function.uncurry A)) :
      Measurable (Function.uncurry (fun x z ↦ U.indicator (fun x ↦ A x z) x)) := by
    exact ma.indicator (hU.measurableSet.preimage measurable_fst)
  obtain ⟨ma,_⟩ := gaussianSourceDensity_and_deriv_measurable (equalKernel μ ν) (fun _ ↦ s) contDiff_const v i mv
  obtain ⟨mb,_⟩ := gaussianSourceDensity_and_deriv_measurable μ (fun _ ↦ s) contDiff_const v i mv
  have mR : Measurable (Function.uncurry R₀) := mI ma
  have mP : Measurable (Function.uncurry P₀) := mI (mb.const_mul _)
  have pair₀ (x : Coord d) (z : Coord q) :
      (P₀ x z)^2/(R₀ x z) = U.indicator (fun x ↦ (p x z)^2/(r x z)) x := by
    by_cases hx : x∈U <;> simp [P₀,R₀,hx]
  have pair₁ (x : Coord d) (z : Coord q) :
      2*(P₀ x z/R₀ x z)*P₁ x z-(P₀ x z/R₀ x z)^2*R₁ x z =
        U.indicator (fun x ↦ 2*(p x z/r x z)*pd x z-(p x z/r x z)^2*rd x z) x := by
    by_cases hx : x∈U <;> simp [P₀,R₀,P₁,R₁,hx]
  have b : ∀ᵐ y ∂J, 0 ≤ P₀ y.1 y.2 ∧ P₀ y.1 y.2 ≤ R₀ y.1 y.2 := by
    exact Eventually.of_forall fun y ↦ by
      by_cases hy : y.1 ∈ U
      · simp only [P₀,R₀,indicator_of_mem hy]
        let ss := Real.toNNReal s
        let hs' : ss ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
        let k := gaussianHeatObservation (q:=q) ss hs'
        let l := mixtureLabel (μ y.1) (ν y.1)
        let m := equalMixture (μ y.1) (ν y.1)
        have lhs : p y.1 y.2 = (1/2:ℝ)*observationDensity k (μ y.1) y.2 := by
          dsimp [p,k,ss]
          rw [gaussianSourceDensity_agrees y.1 y.2 hs.le]
          rfl
        have rhs : r y.1 y.2 = observationDensity k m y.2 := by
          dsimp [r,k,ss,m]
          rw [gaussianSourceDensity_agrees y.1 y.2 hs.le,equalKernel_apply]
          rfl
        have hpos : 0 < observationDensity k m y.2 := gaussianMass_positive hs' m y.2
        have P := gaussianActualLabel_posterior hs' (μ y.1) (ν y.1) y.2
        have T := gaussian_label_posterior_bounds hs' m (measurable_mixtureLabel _ _)
          (mixtureLabel_bounds (μ y.1) (ν y.1)) y.2
        change 0 ≤ observationPredictor k m l y.2 ∧ observationPredictor k m l y.2 ≤ 1 at T
        rw [P,← lhs,← rhs] at T
        rw [← rhs] at hpos
        exact ⟨le_of_not_gt (fun hn ↦ (not_le_of_gt (div_neg_of_neg_of_pos hn hpos)) T.1), (div_le_one hpos).mp T.2⟩
      · simp [R₀,P₀,hy]
  have w : ∀ᵐ z ∂volume, weakDirectionalDerivative volume U (Pi.single i 1)
      (fun x ↦ (P₀ x z)^2/R₀ x z)
      (fun x ↦ 2*(P₀ x z/R₀ x z)*P₁ x z-(P₀ x z/R₀ x z)^2*R₁ x z) := by
    exact Eventually.of_forall fun z ↦ by
      simp_rw [pair₀,pair₁]
      exact gaussianSourceLabelSquare_weakDerivative hΩ hU hUΩ hK hm hv hD hM hμ hDsq hs i z
  have W := weakDirectionalDerivative_label_integrated (μ:=volume) (ν:=volume) (U:=U)
    (Pi.single i 1) P₀ R₀ P₁ R₁ mP mR aP aP' iR' b w
  simpa only [pair₀,pair₁] using W

#print axioms gaussianSourceLabel_integral_weakDerivative
end
end WassersteinHarmonicMapUniqueness
