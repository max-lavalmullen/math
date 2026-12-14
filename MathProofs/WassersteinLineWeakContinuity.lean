import MathProofs.WassersteinLineAllObservables
import MathProofs.WassersteinLineWeakTimeTest

/-! The reconstructed compact-valued law satisfies the actual smooth
tensor continuity tests along almost every source line. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem integrable_signed_observable_flux_on_line {η : Measure ℝ} [SFinite η]
    (κ : Kernel ℝ Y) [IsMarkovKernel κ] (V : ℝ×Y → Y) (mV : Measurable V)
    (iV : Integrable V (η.compProd κ)) {f : Y → ℝ}
    (fs : ContDiff ℝ 1 f) (fc : HasCompactSupport f) :
    Integrable (fun t ↦ ∫ y, fderiv ℝ f y (V (t,y)) ∂κ t) η := by
  let F (p : ℝ×Y) := fderiv ℝ f p.2 (V p)
  have cf := fs.continuous_fderiv le_rfl
  have mF : Measurable F :=
    (continuous_fst.clm_apply continuous_snd :
      Continuous (fun z : (Y →L[ℝ] ℝ) × Y ↦ z.1 z.2)).measurable.comp
        ((cf.measurable.comp measurable_snd).prodMk mV)
  have iF : Integrable F (η.compProd κ) := observable_flux_integrable_of_action iV fs fc
  have a := ((Measure.integrable_compProd_iff iF.aestronglyMeasurable).mp iF).2
  have m : StronglyMeasurable (fun x ↦ ∫ y, F (x,y) ∂κ x) :=
    StronglyMeasurable.integral_kernel_prod_right (κ:=κ) (f:=fun x y ↦ F (x,y)) mF.stronglyMeasurable
  exact a.mono' m.aestronglyMeasurable (ae_of_all _ fun x ↦ norm_integral_le_integral_norm _)

theorem finite_action_line_weak_tensor_tests {Ω : Set E}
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
      ∀ f : Y → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ 0 = 0 → ψ s = 0 →
        (∫ t in Ioc 0 s, (∫ y, f y ∂confinedLaw (β t))*deriv ψ t) =
          -(∫ t in Ioc 0 s, (∫ y,
             fderiv ℝ f y (phaseDirectionalVelocity e v (phaseLineSource A g x t,y))
             ∂confinedLaw (β t))*ψ t) := by
  have P0 := finite_action_line_all_projected_primitives oΩ bΩ ch hv mv hK neK sκ hA line hg hB hs inside
  have Q := phaseLine_projected_action_finite oΩ.measurableSet hA hg hB inside hv e
  filter_upwards [P0,Q] with x px ax
  obtain ⟨β,cβ,hβ,pβ⟩ := px
  let H (u : ℝ) := phaseLineSource A g x u
  have mH : Measurable H :=
    (T).symm.continuous.measurable.comp
      (hA.measurable.comp (measurable_const.prodMk (measurable_id.add_const (g x))))
  let J := (volume : Measure ℝ).restrict (Ioc 0 s)
  let κ' := κ.comap H mH
  letI : IsMarkovKernel κ' := inferInstanceAs (IsMarkovKernel (κ.comap H mH))
  let V (p : ℝ×Y) := phaseDirectionalVelocity e v (H p.1,p.2)
  have mV : Measurable V := by
    unfold V phaseDirectionalVelocity
    exact Finset.measurable_fun_sum _ (fun i _ ↦
      measurable_const.smul ((mv i).comp ((mH.comp measurable_fst).prodMk measurable_snd)))
  have axTime : Integrable (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂κ' u) J := ax.1
  have axState : ∀ᵐ u ∂J, Integrable (fun y ↦ ‖dualEuclidean q (V (u,y))‖^2) (κ' u) := ax.2
  have iV : Integrable V (J.compProd κ') :=
    line_velocity_integrable_of_fiber_square (η:=J) κ' V mV axState axTime
  refine ⟨β,cβ,hβ,?_⟩
  intro f fs fc ψ ψc ψ0 ψs
  let F (t : ℝ) := ∫ y, fderiv ℝ f y (V (t,y)) ∂confinedLaw (β t)
  have iF0 := integrable_signed_observable_flux_on_line κ' V mV iV
    (fs.of_le (by simp)) fc
  have iF : Integrable F J := by
    apply iF0.congr
    filter_upwards [hβ] with t ht
    change (∫ y, fderiv ℝ f y (V (t,y)) ∂κ (H t)) =
      ∫ y, fderiv ℝ f y (V (t,y)) ∂confinedLaw (β t)
    rw [ht]
  exact weak_time_test_of_integral_primitive hs iF ψc ψ0 ψs (pβ f fs fc)

#print axioms integrable_signed_observable_flux_on_line
#print axioms finite_action_line_weak_tensor_tests
end
end WassersteinHarmonicMapUniqueness
