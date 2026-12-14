import MathProofs.WassersteinCountableObservableJets
import MathProofs.WassersteinConfinedMetric

/-! Compact-supported observable continuity equations are closed under
uniform first-jet approximation and a finite L¹ velocity budget. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1200000
variable {q : ℕ} {K : Set (Coord q)} {Z : Type*} [MeasurableSpace Z]
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K

def observableResidual (a b : P) (ρ : Measure (Z×Y)) (W : Z×Y → Y) (f : Y → ℝ) : ℝ :=
  (∫ y : K, f y ∂(b : Measure K)) - (∫ y : K, f y ∂(a : Measure K)) -
    ∫ p, fderiv ℝ f p.2 (W p) ∂ρ

theorem compact_endpoint_observable_difference (hK : IsCompact K) (a : P)
    {f g : Y → ℝ} (cf : Continuous f) (cg : Continuous g)
    {ε : ℝ} (err : ∀ y ∈ K, ‖f y-g y‖ ≤ ε) :
    ‖(∫ y : K, f y ∂(a : Measure K)) - ∫ y : K, g y ∂(a : Measure K)‖ ≤ ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let m : Measure K := a
  haveI : IsProbabilityMeasure m := a.property
  have iF : Integrable (fun y : K ↦ f y) m :=
    (cf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iG : Integrable (fun y : K ↦ g y) m :=
    (cg.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ‖(∫ y : K, f y ∂m) - ∫ y : K, g y ∂m‖ ≤ _
  rw [← integral_sub iF iG]
  simpa [measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ:=m) (f:=fun y : K ↦ f y-g y)
      (ae_of_all _ (fun y ↦ err y y.property)))

theorem observable_flux_integrable_of_action {ρ : Measure (Z×Y)} {W : Z×Y → Y}
    (iW : Integrable W ρ) {f : Y → ℝ} (fs : ContDiff ℝ 1 f) (fc : HasCompactSupport f) :
    Integrable (fun p ↦ fderiv ℝ f p.2 (W p)) ρ := by
  have cf := fs.continuous_fderiv le_rfl
  obtain ⟨C,hC⟩ := cf.bounded_above_of_compact_support (fc.fderiv ℝ)
  refine (iW.norm.const_mul (max C 0)).mono' ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd :
      Continuous (fun z : (Y →L[ℝ] ℝ) × Y ↦ z.1 z.2)).measurable.comp_aemeasurable
        (((cf.measurable.comp measurable_snd).aemeasurable).prodMk iW.aemeasurable)
      |>.aestronglyMeasurable
  · exact ae_of_all _ (fun p ↦ by
      exact ((fderiv ℝ f p.2).le_opNorm (W p)).trans
        (mul_le_mul_of_nonneg_right ((hC p.2).trans (le_max_left _ _)) (norm_nonneg _)))

theorem compact_observable_flux_difference {ρ : Measure (Z×Y)} {W : Z×Y → Y}
    (iW : Integrable W ρ) (supp : ∀ᵐ p ∂ρ, p.2 ∈ K)
    {f g : Y → ℝ} (fs : ContDiff ℝ 1 f) (gs : ContDiff ℝ 1 g)
    (fc : HasCompactSupport f) (gc : HasCompactSupport g)
    {ε : ℝ} (err : ∀ y ∈ K, ‖fderiv ℝ f y-fderiv ℝ g y‖ ≤ ε) :
    ‖(∫ p, fderiv ℝ f p.2 (W p) ∂ρ) - ∫ p, fderiv ℝ g p.2 (W p) ∂ρ‖
      ≤ ε * ∫ p, ‖W p‖ ∂ρ := by
  have iF := observable_flux_integrable_of_action iW fs fc
  have iG := observable_flux_integrable_of_action iW gs gc
  rw [← integral_sub iF iG, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (iF.sub iG).norm (iW.norm.const_mul _) ?_)
  filter_upwards [supp] with p hp
  change ‖(fderiv ℝ f p.2 - fderiv ℝ g p.2) (W p)‖ ≤ ε*‖W p‖
  exact ((fderiv ℝ f p.2 - fderiv ℝ g p.2).le_opNorm (W p)).trans
    (mul_le_mul_of_nonneg_right (err p.2 hp) (norm_nonneg _))

theorem all_observable_residuals_zero_of_jet_dense (hK : IsCompact K) (a b : P)
    {ρ : Measure (Z×Y)} {W : Z×Y → Y}
    (iW : Integrable W ρ) (supp : ∀ᵐ p ∂ρ, p.2 ∈ K)
    {f : ℕ → Y → ℝ} (sf : ∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n))
    (dense : ∀ (g : Y → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
        ∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ y ∈ K,
          ‖f n y-g y‖ < ε ∧ ‖fderiv ℝ (f n) y-fderiv ℝ g y‖ < ε)
    (zero : ∀ n, observableResidual a b ρ W (f n) = 0) :
    ∀ (g : Y → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      observableResidual a b ρ W g = 0 := by
  intro g gs gc
  let D := observableResidual a b ρ W g
  let L := ∫ p, ‖W p‖ ∂ρ
  have l0 : 0 ≤ L := integral_nonneg (fun _ ↦ norm_nonneg _)
  by_contra! h
  have d0 : 0 < ‖D‖ := norm_pos_iff.mpr h
  have p : 0 < 2+L := by linarith
  let ε := ‖D‖ / (2*(2+L))
  have εp : 0 < ε := div_pos d0 (by positivity)
  obtain ⟨n,err⟩ := dense g gs gc ε εp
  have F (m : P) := compact_endpoint_observable_difference hK m (sf n).1.continuous gs.continuous
    (fun y hy ↦ (err y hy).1.le)
  have G := compact_observable_flux_difference iW supp ((sf n).1.of_le (by simp))
    (gs.of_le (by simp)) (sf n).2 gc (fun y hy ↦ (err y hy).2.le)
  have H : ‖observableResidual a b ρ W (f n) - observableResidual a b ρ W g‖ ≤ ε+ε+ε*L := by
    unfold observableResidual
    rw [show ∀ a b c d e f : ℝ, (a-b-c)-(d-e-f) = ((a-d)-(b-e))-(c-f)
        from fun _ _ _ _ _ _ ↦ by ring]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (F b) (F a))) G)
  rw [zero n] at H
  have algebra : ε+ε+ε*L = ‖D‖/2 := by
    dsimp [ε]
    field_simp [p.ne'] <;> ring
  rw [algebra] at H
  change ‖(0:ℝ)-D‖ ≤ ‖D‖/2 at H
  have eqN : ‖(0:ℝ)-D‖ = ‖D‖ := by
    simpa only [sub_zero] using norm_sub_rev (0:ℝ) D
  rw [eqN] at H
  linarith

#print axioms compact_endpoint_observable_difference
#print axioms observable_flux_integrable_of_action
#print axioms compact_observable_flux_difference
#print axioms all_observable_residuals_zero_of_jet_dense
end
end WassersteinHarmonicMapUniqueness
