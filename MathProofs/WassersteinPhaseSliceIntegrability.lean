import MathProofs.WassersteinPhaseWeakDisintegration
import MathProofs.WassersteinExpandingCutoff

/-! Uniform compact-slice bounds for Gaussian probes on the original
phase law and its L² velocity, with no assumption of a target density. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem phase_slice_bounded_mul_integrable {d q : ℕ} {Ω U : Set (Coord d)}
    {D : Set (Coord q)} (hU : MeasurableSet U) (hD : IsCompact D)
    (hK : IsCompact (closure U)) {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {A W : Phase d q → ℝ} (mA : Measurable A)
    (cA : ContinuousOn A (closure U ×ˢ D)) (iW : Integrable W (phaseMeasure Ω κ)) :
    Integrable (fun p ↦ U.indicator (fun _ ↦ A p * W p) p.1) (phaseMeasure Ω κ) := by
  let ν := phaseMeasure Ω κ
  obtain ⟨C,hC⟩ := (hK.prod hD).bddAbove_image (continuous_norm.comp_continuousOn cA)
  have hd : ∀ᵐ p ∂ν, p.2 ∈ D := by
    apply Measure.ae_compProd_of_ae_ae (hD.measurableSet.preimage measurable_snd)
    filter_upwards [hκ] with x hx
    exact ae_iff.mpr hx
  have hM : AEStronglyMeasurable (fun p : Phase d q ↦ U.indicator (fun _ ↦ A p*W p) p.1) ν := by
    convert (mA.aestronglyMeasurable.mul iW.aestronglyMeasurable).indicator (hU.preimage measurable_fst) using 1

  apply (iW.norm.const_mul (max C 0)).mono' hM
  filter_upwards [hd] with p hp
  by_cases hx : p.1 ∈ U
  · rw [indicator_of_mem hx,norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC (mem_image_of_mem _ ⟨subset_closure hx,hp⟩)).trans
      (le_max_left _ _)) (norm_nonneg _)
  · rw [indicator_of_notMem hx,norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

theorem compact_target_cutoff_one {q : ℕ} {D : Set (Coord q)} (hD : IsCompact D) :
    ∃ η : Coord q → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      ∀ y ∈ D, η =ᶠ[𝓝 y] fun _ ↦ 1 := by
  obtain ⟨R,hR⟩ := hD.bddAbove_image continuous_norm.continuousOn
  let S := max R 0 + 1
  have hs : 0 < S := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  refine ⟨expandingTargetCutoff (Coord q) S,expandingTargetCutoff_smooth _ _,
    expandingTargetCutoff_compact _ hs.ne',?_⟩
  intro y hy
  apply expandingTargetCutoff_eventually_one
  have h := (hR (mem_image_of_mem _ hy)).trans (le_max_left R 0)
  dsimp [S]
  linarith

theorem gaussian_real_heat_measurable_on_phase {d q : ℕ} {τ : Coord d → ℝ}
    (hτ : Measurable τ) (z : Coord q) :
    Measurable (fun p : Phase d q ↦ gaussianRealHeatKernel (τ p.1) p.2 z) := by
  unfold gaussianRealHeatKernel heatNormalizingConstant
  have mτ : Measurable (fun p : Phase d q ↦ τ p.1) := hτ.comp measurable_fst
  have hg (j : Fin q) : Measurable (fun p : Phase d q ↦ (z j-p.2 j)^2) :=
    (measurable_const.sub ((measurable_pi_apply j).comp measurable_snd)).pow_const 2
  exact (((mτ.const_mul (4*Real.pi)).sqrt).inv.pow_const _).mul
    (((Finset.measurable_sum _ fun j _ ↦ hg j).neg.div (mτ.const_mul 4)).exp)

theorem gaussian_real_heat_continuous_on_phase {d q : ℕ} {τ : Coord d → ℝ}
    (hτ : Continuous τ) (z : Coord q) {S : Set (Phase d q)}
    (h0 : ∀ p ∈ S, 0 < τ p.1) :
    ContinuousOn (fun p : Phase d q ↦ gaussianRealHeatKernel (τ p.1) p.2 z) S := by
  intro p hp
  have H : ContinuousAt (fun p : Phase d q ↦ (τ p.1,p.2)) p :=
    ((hτ.comp continuous_fst).prodMk continuous_snd).continuousAt
  have K := (gaussianKernel_contDiffAt_pos (p:=(τ p.1,p.2)) (h0 p hp) z).continuousAt
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.comp (f := fun w : Phase d q ↦ (τ w.1,w.2)) K H

#print axioms phase_slice_bounded_mul_integrable
#print axioms compact_target_cutoff_one
end
end WassersteinHarmonicMapUniqueness
