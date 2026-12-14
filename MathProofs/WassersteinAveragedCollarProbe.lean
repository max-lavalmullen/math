import MathProofs.WassersteinChordProbeTranslation
import MathProofs.WassersteinDirectionalAverage

/-! Average the translated collar trace in time. The bound uses the
finite direction mass and the original collar trace only. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000

theorem averaged_collar_probe_integral_le {E Z : Type*}
    [MeasurableSpace E] [MeasurableSpace Z] [Add E] [MeasurableAdd₂ E]
    {μ : Measure E} {ν : Measure Z} [SFinite μ] [IsFiniteMeasure ν]
    [μ.IsAddRightInvariant] {w : ℝ×Z → E} (mw : Measurable w)
    {D : Set (E×Z)} {C : Set E} (mC : MeasurableSet C)
    (reach : ∀ u ∈ Icc (0:ℝ) 1, ∀ᵐ p ∂(μ.prod ν).restrict D, p.1+w (u,p.2) ∈ C)
    {f : E → ℝ} (mf : Measurable f) (nn : ∀ x, 0 ≤ f x)
    (int : Integrable f (μ.restrict C)) :
    Integrable (fun p : E×Z ↦ ∫ u, f (p.1+w (u,p.2)) ∂directionTime) ((μ.prod ν).restrict D) ∧
    (∫ p in D, ∫ u, f (p.1+w (u,p.2)) ∂directionTime ∂μ.prod ν) ≤
      (ν univ).toReal*(∫ x in C, f x ∂μ) := by
  let ρ := (μ.prod ν).restrict D
  let F (u : ℝ) (p : E×Z) := f (p.1+w (u,p.2))
  have mF : Measurable (uncurry F) :=
    mf.comp ((measurable_fst.comp measurable_snd).add
      (mw.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  let B := (ν univ).toReal*(∫ x in C, f x ∂μ)
  have H : ∀ᵐ u ∂directionTime, Integrable (F u) ρ ∧ (∫ p, F u p ∂ρ) ≤ B := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ))
      (s:=Icc 0 1) measurableSet_Icc] with u hu
    exact restricted_chord_probe_integral_le (mw.comp (measurable_const.prodMk measurable_id))
      mC (reach u hu) mf nn int
  have J : Integrable (uncurry F) (directionTime.prod ρ) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).mpr
    refine ⟨H.mono (fun _ h ↦ h.1),?_⟩
    apply Integrable.of_bound mF.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable B
    filter_upwards [H] with u hu
    have nnJ : 0 ≤ ∫ p, F u p ∂ρ := integral_nonneg fun _ ↦ nn _
    change ‖∫ p, ‖F u p‖ ∂ρ‖ ≤ B
    have N (p : E×Z) : ‖F u p‖ = F u p := Real.norm_of_nonneg (nn _)
    simp_rw [N,Real.norm_of_nonneg nnJ]
    exact hu.2
  have k : Integrable (uncurry (fun p u ↦ F u p)) (ρ.prod directionTime) := J.swap
  refine ⟨k.integral_prod_left,?_⟩
  change (∫ p, ∫ u, F u p ∂directionTime ∂ρ) ≤ B
  rw [integral_integral_swap k]
  calc
    _ ≤ ∫ _ : ℝ, B ∂directionTime :=
      integral_mono_ae J.integral_prod_left (integrable_const _) (H.mono fun _ h ↦ h.2)
    _ = B := by simp [measureReal_def]

#print axioms averaged_collar_probe_integral_le
end
end WassersteinHarmonicMapUniqueness
