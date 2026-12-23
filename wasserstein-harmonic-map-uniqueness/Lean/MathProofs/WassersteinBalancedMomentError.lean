import MathProofs.WassersteinBalancedSmoothedMoment
import MathProofs.WassersteinContinuousLawLift

/-! A signed test moment of the balanced law approaches the actual
continuous representative, using only a.e. equality to the kernel. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory Function
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {q : ℕ}
local notation "Y" => Coord q

theorem markov_test_bound (l : Measure Y) [IsProbabilityMeasure l]
    {f : Y → ℝ} {B : ℝ} (H : ∀ z, ‖f z‖ ≤ B) :
    ‖∫ z, f z ∂l‖ ≤ B := by
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=l) (ae_of_all _ H))

theorem phase_balanced_moment_error {s t ε : ℝ} (l : Kernel ℝ Y) [IsMarkovKernel l]
    {K : Set Y} (β : ℝ → ProbabilityMeasure K)
    (agree : ∀ᵐ u ∂phaseLineTime s, confinedLaw (β u) = l u)
    {η : ℝ → ℝ} (ηc : Continuous η) (ηk : HasCompactSupport η)
    (η0 : ∀ u, 0 ≤ η u) (ηn : (∫ u, η u ∂volume) = 1)
    (ηS : ∀ u ∉ Icc (-ε) ε, η u = 0) (ht : ε < t) (hs : t+ε ≤ s)
    {χ c f : Y → ℝ} (χc : Continuous χ) (χk : HasCompactSupport χ)
    (χ0 : ∀ z, 0 ≤ χ z) (χn : (∫ z, χ z ∂volume) = 1)
    (cc : Continuous c) (ci : Integrable c volume) (c0 : ∀ z, 0 ≤ c z)
    (fc : Continuous f) (fk : HasCompactSupport f)
    {E₁ E₂ : ℝ}
    (space : ∀ y, |spatialSmoothedTest volume χ f y - f y| ≤ E₁)
    (time : ∀ u ∈ Ioc 0 s, t-u ∈ Icc (-ε) ε →
      |(∫ z, f z ∂confinedLaw (β u))-(∫ z, f z ∂confinedLaw (β t))| ≤ E₂)
    {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    let ρ := (phaseLineTime s).compProd l
    let r := phaseBalancedDensity ρ η χ c δ
    |(∫ z, f z ∂(volume.withDensity fun z ↦ ENNReal.ofReal (r (t,z)))) -
      (∫ z, f z ∂confinedLaw (β t))| ≤
        (1-δ)*(E₁+E₂)+δ*|(∫ z, c z*f z ∂volume)-(∫ z, f z ∂confinedLaw (β t))| := by
  intro ρ r
  let G := spatialSmoothedTest (volume : Measure Y) χ f
  let m := ∫ z, f z ∂confinedLaw (β t)
  obtain ⟨B,hB⟩ := compact_fun_uniform_norm_bound fc fk
  have gB := spatial_smoothed_test_bound (volume : Measure Y)
    (χc.integrable_of_hasCompactSupport χk) χ0 χn hB
  have mg := spatial_smoothed_test_measurable (volume : Measure Y) χc.measurable fc.measurable
  have mgL : Measurable (fun u ↦ ∫ y, G y ∂l u) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=l)
      (f:=fun _ y ↦ G y) (mg.comp measurable_snd).stronglyMeasurable).measurable
  have spaceL (u : ℝ) : |(∫ y, G y ∂l u)-(∫ y, f y ∂l u)| ≤ E₁ := by
    have ig := Integrable.of_bound (μ:=l u) mg.aestronglyMeasurable B (ae_of_all _ gB)
    have jg := Integrable.of_bound (μ:=l u) fc.aestronglyMeasurable B (ae_of_all _ hB)
    rw [← integral_sub ig jg,← Real.norm_eq_abs]
    apply markov_test_bound
    exact fun y ↦ by simpa only [Real.norm_eq_abs] using space y
  have hAE : ∀ᵐ u ∂phaseLineTime s, t-u ∈ Icc (-ε) ε →
      |(∫ y, G y ∂l u)-m| ≤ E₁+E₂ := by
    filter_upwards [agree,ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc 0 s)
      measurableSet_Ioc] with u hu hdom huη
    have h := spaceL u
    have j := time u hdom huη
    rw [hu] at j
    calc
      _ ≤ |(∫ y, G y ∂l u)-(∫ y, f y ∂l u)|+|(∫ y, f y ∂l u)-m| := by
        rw [show (∫ y, G y ∂l u)-m = ((∫ y, G y ∂l u)-(∫ y, f y ∂l u))+
          ((∫ y, f y ∂l u)-m) by ring]
        exact abs_add_le _ _
      _ ≤ _ := add_le_add h j
  have he := interior_weighted_time_test_error (ηc.integrable_of_hasCompactSupport ηk)
    η0 ηn ηS ht hs mgL.aestronglyMeasurable
    ⟨B,fun u ↦ markov_test_bound (l u) gB⟩ hAE
  rw [phase_balanced_test_moment l ηc ηk η0 ηn ηS ht hs χc χk χ0 χn cc ci c0 fc fk δ0 δ1]
  let I := ∫ u, η (t-u)*(∫ y, G y ∂l u) ∂phaseLineTime s
  let C := ∫ z, c z*f z ∂volume
  change |(1-δ)*I+δ*C-m| ≤ (1-δ)*(E₁+E₂)+δ*|C-m|
  rw [show (1-δ)*I+δ*C-m = (1-δ)*(I-m)+δ*(C-m) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr δ1),abs_of_nonneg δ0]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr δ1)) _

#print axioms markov_test_bound
#print axioms phase_balanced_moment_error
end
end WassersteinHarmonicMapUniqueness
