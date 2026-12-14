import MathProofs.WassersteinLineAction
import MathProofs.WassersteinObservableResidual

/-! An almost-everywhere source line has one representative satisfying
the exact integrated equation for every smooth compact target observable. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem line_velocity_integrable_of_fiber_square {η : Measure ℝ} [IsFiniteMeasure η]
    (κ : Kernel ℝ Y) [IsMarkovKernel κ] (V : ℝ×Y → Y) (mV : Measurable V)
    (state : ∀ᵐ t ∂η, Integrable (fun y ↦ ‖dualEuclidean q (V (t,y))‖^2) (κ t))
    (time : Integrable (fun t ↦ ∫ y, ‖dualEuclidean q (V (t,y))‖^2 ∂κ t) η) :
    Integrable V (η.compProd κ) := by
  let W (p : ℝ×Y) := dualEuclidean q (V p)
  have mW : Measurable W := (dualEuclidean q).measurable.comp mV
  have iN : Integrable (fun p ↦ ‖W p‖^2) (η.compProd κ) := by
    apply (Measure.integrable_compProd_iff ((mW.norm.pow_const 2).aestronglyMeasurable)).mpr
    refine ⟨state,?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using time
  have iW : Integrable W (η.compProd κ) :=
    ((memLp_two_iff_integrable_sq_norm mW.aestronglyMeasurable).mpr iN).integrable (by norm_num)
  exact ((phaseCoordinatesToEuclidean q).symm.toContinuousLinearMap.integrable_comp iW)

theorem compact_line_residual_uses_representative {K : Set Y} (hK : IsCompact K)
    {s t : ℝ} (ht : t ∈ Icc 0 s)
    (κ : Kernel ℝ Y) [IsMarkovKernel κ] (V : ℝ×Y → Y)
    (β : ℝ → ProbabilityMeasure K)
    (same : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 s), confinedLaw (β u) = κ u)
    (iV : Integrable V (((volume : Measure ℝ).restrict (Ioc 0 t)).compProd κ))
    {f : Y → ℝ} (fs : ContDiff ℝ 1 f) (fc : HasCompactSupport f) :
    observableResidual (β 0) (β t) (((volume : Measure ℝ).restrict (Ioc 0 t)).compProd κ) V f = 0 ↔
      (∫ y, f y ∂confinedLaw (β t)) = (∫ y, f y ∂confinedLaw (β 0)) +
        ∫ u in 0..t, ∫ y, fderiv ℝ f y (V (u,y)) ∂confinedLaw (β u) := by
  have ms := (MeasurableEmbedding.subtype_coe hK.measurableSet)
  have epEq (a : ProbabilityMeasure K) :
      (∫ y, f y ∂confinedLaw a) = ∫ y : K, f y ∂(a : Measure K) := ms.integral_map f
  have A := observable_flux_integrable_of_action iV fs fc
  have incl : Ioc (0:ℝ) t ⊆ Ioc 0 s := fun _ hu ↦ ⟨hu.1,hu.2.trans ht.2⟩
  have C : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 t), confinedLaw (β u) = κ u :=
    ae_mono (Measure.restrict_mono_set volume incl) same
  have eq : (∫ p, fderiv ℝ f p.2 (V p) ∂((volume : Measure ℝ).restrict (Ioc 0 t)).compProd κ) =
      ∫ u in 0..t, ∫ y, fderiv ℝ f y (V (u,y)) ∂confinedLaw (β u) := by
    rw [Measure.integral_compProd A,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [C] with u hu
    rw [hu]
  rw [observableResidual, eq]
  simp_rw [epEq]
  constructor <;> intro h <;> linarith only [h]

theorem finite_action_line_all_projected_primitives {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (sκ : ∀ᵐ x ∂(volume.restrict ((T) ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω) :
    ∀ᵐ x ∂μ.restrict B, ∃ β : ℝ → ProbabilityMeasure K,
      ContinuousOn β (Icc 0 s) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        confinedLaw (β t) = κ (phaseLineSource A g x t)) ∧
      ∀ f : Y → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t ∈ Icc 0 s,
        (∫ y, f y ∂confinedLaw (β t)) =
          (∫ y, f y ∂confinedLaw (β 0)) +
          ∫ u in 0..t, ∫ y,
            fderiv ℝ f y (phaseDirectionalVelocity e v (phaseLineSource A g x u,y))
            ∂confinedLaw (β u) := by
  obtain ⟨φ,φs,φd⟩ := compact_target_has_countable_uniform_jet_tests hK
  have P0 := finite_action_line_projected_primitives oΩ bΩ ch hv hK neK sκ hA line hg hB hs inside
    φ (fun i ↦ (φs i).1) (fun i ↦ (φs i).2)
  have Q := phaseLine_projected_action_finite oΩ.measurableSet hA hg hB inside hv e
  have S := phaseLine_ae_pull_of_inside oΩ.measurableSet hA hg hB inside sκ
  filter_upwards [P0,Q,S] with x px ax sx
  obtain ⟨β,cβ,mβ,pβ⟩ := px
  refine ⟨β,cβ,mβ,?_⟩
  intro f fs fc t ht
  let H (u : ℝ) := phaseLineSource A g x u
  have mH : Measurable H :=
    (T).symm.continuous.measurable.comp
      (hA.measurable.comp (measurable_const.prodMk (measurable_id.add_const (g x))))
  let J := (volume : Measure ℝ).restrict (Ioc 0 t)
  let J₀ := (volume : Measure ℝ).restrict (Ioc 0 s)
  let κ' := κ.comap H mH
  letI : IsMarkovKernel κ' := inferInstanceAs (IsMarkovKernel (κ.comap H mH))
  let V (p : ℝ×Y) := phaseDirectionalVelocity e v (H p.1,p.2)
  have mV : Measurable V := by
    unfold V phaseDirectionalVelocity
    exact Finset.measurable_fun_sum _ (fun i _ ↦
      measurable_const.smul ((mv i).comp ((mH.comp measurable_fst).prodMk measurable_snd)))
  have incl : Ioc (0:ℝ) t ⊆ Ioc 0 s := fun _ hu ↦ ⟨hu.1,hu.2.trans ht.2⟩
  have sub : J ≤ J₀ := Measure.restrict_mono_set volume incl
  have axTime : Integrable (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂κ' u) J₀ := ax.1
  have axState : ∀ᵐ u ∂J₀, Integrable (fun y ↦ ‖dualEuclidean q (V (u,y))‖^2) (κ' u) := ax.2
  have iV : Integrable V (J.compProd κ') :=
    line_velocity_integrable_of_fiber_square (η:=J) κ' V mV
      (ae_mono sub axState) (axTime.mono_measure sub)
  have sx' : ∀ᵐ u ∂J, (κ' u) Kᶜ = 0 := ae_mono sub sx
  have hS : ∀ᵐ p ∂J.compProd κ', p.2 ∈ K := by
    apply Measure.ae_compProd_of_ae_ae (hK.measurableSet.preimage measurable_snd)
    filter_upwards [sx'] with u hu
    exact ae_iff.mpr hu
  have eq (z : Y → ℝ) (zs : ContDiff ℝ ∞ z) (zc : HasCompactSupport z) :=
    compact_line_residual_uses_representative hK ht κ' V β mβ iV (zs.of_le (by simp)) zc
  have h0 (n : ℕ) : observableResidual (β 0) (β t) (J.compProd κ') V (φ n) = 0 :=
    (eq (φ n) (φs n).1 (φs n).2).mpr (pβ n t ht)
  exact (eq f fs fc).mp (all_observable_residuals_zero_of_jet_dense hK (β 0) (β t)
    iV hS φs φd h0 f fs fc)

#print axioms line_velocity_integrable_of_fiber_square
#print axioms compact_line_residual_uses_representative
#print axioms finite_action_line_all_projected_primitives
end
end WassersteinHarmonicMapUniqueness
