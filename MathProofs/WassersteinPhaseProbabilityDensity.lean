import MathProofs.WassersteinSpatialActionIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! On interior times the real phase density integrates to one. Adding a
normalized stationary floor preserves that mass exactly. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => (Fin q → ℝ)
private abbrev phaseDensityTime (s : ℝ) : Measure ℝ := volume.restrict (Ioc 0 s)

theorem phase_regularized_density_mass {s t ε : ℝ} (l : Kernel ℝ Y) [IsMarkovKernel l]
    {η : ℝ → ℝ} (mη : Measurable η) (pη : ∀ u, 0 ≤ η u)
    (iη : Integrable η volume) (nη : (∫ u, η u ∂volume) = 1)
    (bη : ∃ C, ∀ u, η u ≤ C) (sη : ∀ u ∉ Icc (-ε) ε, η u = 0)
    (ht0 : ε < t) (hts : t+ε ≤ s)
    {χ : Y → ℝ} (mχ : Measurable χ) (pχ : ∀ z, 0 ≤ χ z)
    (iχ : Integrable χ volume) (nχ : (∫ z, χ z ∂volume) = 1)
    (bχ : ∃ C, ∀ z, χ z ≤ C) :
    let ρ := (phaseDensityTime s).compProd l
    let f (z : Y) := ∫ p, χ (z-p.2) * η (t-p.1) ∂ρ
    Integrable f volume ∧ (∀ z, 0 ≤ f z) ∧ ∫ z, f z ∂volume = 1 := by
  intro ρ f
  let V (p : ℝ×Y) := η (t-p.1)
  have mV : Measurable V := mη.comp (measurable_const.sub measurable_fst)
  have pV : ∀ p, 0 ≤ V p := fun _ ↦ pη _
  obtain ⟨C,hC⟩ := bη
  have iV : Integrable V ρ := by
    have J := (integrable_const (1 : ℝ) (μ:=ρ)).bdd_mul mV.aestronglyMeasurable
      ⟨C,fun p ↦ by rw [Real.norm_of_nonneg (pV p)]; exact hC _⟩
    simpa only [mul_one] using J
  have L := spatial_regularizer_integral ρ Prod.snd measurable_snd mχ pχ iχ nχ bχ mV pV iV
  refine ⟨L.1,fun z ↦ integral_nonneg (fun p ↦ mul_nonneg (pχ _) (pV _)),L.2.trans ?_⟩
  have eq : (∫ p, V p ∂ρ) = ∫ u, η (t-u) ∂(phaseDensityTime s) := by
    rw [show ρ = (phaseDensityTime s).compProd l from rfl, Measure.integral_compProd iV]
    simp [V,measureReal_def]
  rw [eq,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ pη (t-u))
    (mη.comp (measurable_const.sub measurable_id)).aestronglyMeasurable]
  have nη' : (∫⁻ u, ENNReal.ofReal (η u) ∂volume) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal iη (ae_of_all _ pη),nη,ENNReal.ofReal_one]
  rw [show (∫⁻ u, ENNReal.ofReal (η (t-u)) ∂(phaseDensityTime s)) = 1 from
    shifted_time_regularizer_mass _ nη' (fun u hu ↦ by simp [sη u hu]) ht0 hts,
    ENNReal.toReal_one]

theorem phase_mixed_density_probability {f c : Y → ℝ} (hf : Integrable f volume)
    (hc : Integrable c volume) (pf : ∀ z, 0 ≤ f z) (pc : ∀ z, 0 ≤ c z)
    (nf : (∫ z, f z ∂volume) = 1) (nc : (∫ z, c z ∂volume) = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal ((1-δ)*f z+δ*c z))) := by
  let F (z : Y) := (1-δ)*f z + δ*c z
  have hF : Integrable F volume := (hf.const_mul _).add (hc.const_mul _)
  have pF : ∀ z, 0 ≤ F z := fun z ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) (pf z)) (mul_nonneg hδ0 (pc z))
  have nF : (∫ z, F z ∂volume) = 1 := by
    unfold F
    rw [integral_add (hf.const_mul _) (hc.const_mul _),integral_const_mul,integral_const_mul,nf,nc]
    ring
  refine ⟨?_⟩
  change volume.withDensity (fun z ↦ ENNReal.ofReal (F z)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ pF),nF,ENNReal.ofReal_one]

#print axioms phase_regularized_density_mass
#print axioms phase_mixed_density_probability
end
end WassersteinHarmonicMapUniqueness
