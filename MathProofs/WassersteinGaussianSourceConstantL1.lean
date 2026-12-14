import MathProofs.WassersteinGaussianLabelUniformEnvelope
import MathProofs.WassersteinGaussianSourceJointMeasurable

/-! The smoothed density and its genuine source derivative are jointly
L¹ on compact source regions and the whole ambient target. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSource_constant_jointL1 {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : MeasurableSet Ω) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω) (hK : IsCompact (closure U))
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {R : ℝ} (hR : 0 ≤ R) (hDsq : ∀ y ∈ D, heatNormSq y ≤ R)
    {s : ℝ} (hs : 0 < s) (i : Fin d) (mv : Measurable (v i)) :
    let J := (volume : Measure (Coord d)).prod (volume : Measure (Coord q))
    let A (p : Coord d × Coord q) := U.indicator (fun x ↦ gaussianSourceDensity (fun _ ↦ s) κ x p.2) p.1
    let B (p : Coord d × Coord q) := U.indicator (fun x ↦ gaussianSourceDensityDeriv (fun _ ↦ s) κ v i x p.2) p.1
    Integrable A J ∧ Integrable B J := by
  intro J A B
  let F (p : Phase d q) := 1+∑ j,|v i p j|
  let W := U.indicator (fun x ↦ ∫ y,F (x,y) ∂κ x)
  have vi (j : Fin q) : Integrable (fun p ↦ v i p j) (phaseMeasure Ω κ) :=
    (admissible_coordinate_memLp hv i j).integrable (by norm_num)
  have iF : Integrable F (phaseMeasure Ω κ) :=
    (integrable_const 1).add (integrable_finset_sum Finset.univ fun j _ ↦ (vi j).abs)
  have iW : Integrable W volume := indicator_integral_fiber_integrable hΩ hUΩ (F:=F) (by
    convert iF.indicator (hU.preimage measurable_fst) using 1)
  have FU : ∀ᵐ x ∂volume, x ∈ Ω →
      ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x) :=
    (ae_restrict_iff' hΩ).mp (ae_all_iff.mpr fun j ↦
      ((Measure.integrable_compProd_iff (vi j).aestronglyMeasurable).mp (vi j)).1)
  have UU : ∀ᵐ x ∂volume, x ∈ Ω → κ x Dᶜ = 0 := (ae_restrict_iff' hΩ).mp hκ
  obtain ⟨P,iP,P0,PB⟩ := gaussianSource_constant_envelopes (d:=d) (q:=q) hs hR
  obtain ⟨mA,mB⟩ := gaussianSourceDensity_and_deriv_measurable κ (fun _ ↦ s) contDiff_const v i mv
  have mA' : Measurable A := by
    exact mA.indicator (hU.preimage measurable_fst)
  have mB' : Measurable B := by
    exact mB.indicator (hU.preimage measurable_fst)
  have IF : Integrable (U.indicator (fun _ : Coord d ↦ (1:ℝ))) volume := by
    apply (integrable_indicator_iff hU).mpr
    exact integrableOn_const ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hFst : QuasiMeasurePreserving (Prod.fst : Coord d × Coord q → Coord d) J volume :=
    quasiMeasurePreserving_fst
  constructor
  · apply (IF.mul_prod iP).mono' mA'.aestronglyMeasurable
    filter_upwards [hFst.ae FU,hFst.ae UU] with p hp hq
    by_cases h : p.1∈U
    · have H := PB v i p.1 ((ae_iff.mpr (hq (hUΩ h))).mono hDsq) (hp (hUΩ h)) p.2
      change |A p| ≤ U.indicator (fun _ ↦ (1:ℝ)) p.1 * P p.2
      simp only [A,indicator_of_mem h,one_mul,abs_of_nonneg H.1]
      exact H.2.1
    · simp [A,h]
  · apply (iW.mul_prod iP).mono' mB'.aestronglyMeasurable
    filter_upwards [hFst.ae FU,hFst.ae UU] with p hp hq
    by_cases h : p.1∈U
    · have H := PB v i p.1 ((ae_iff.mpr (hq (hUΩ h))).mono hDsq) (hp (hUΩ h)) p.2
      change |B p| ≤ W p.1*P p.2
      simp only [B,W,indicator_of_mem h,F]
      rw [mul_comm]
      exact H.2.2
    · simp [B,W,h]

#print axioms gaussianSource_constant_jointL1
end
end WassersteinHarmonicMapUniqueness
