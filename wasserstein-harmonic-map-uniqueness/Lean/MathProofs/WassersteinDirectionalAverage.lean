import MathProofs.WassersteinDirectionalFTC
import Mathlib.MeasureTheory.Group.Integral

/-! Averaging simultaneous source translations is a contraction on the
nonnegative joint directional action, with constant exactly one. -/
open MeasureTheory MeasureTheory.Measure Set Filter
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def directionTime : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure directionTime := ⟨by simp [directionTime,Real.volume_Icc]⟩

theorem integral_directional_average
    (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant]
    (ν : Measure E) [SFinite ν] {g : E × E → ℝ}
    (mg : Measurable g) (nn : ∀ p, 0 ≤ g p) (ig : Integrable g (μ.prod ν)) (t : ℝ) :
    let A (u : ℝ) (p : E × E) := g (p.1+(u*t) • p.2,p.2)
    Integrable (fun p ↦ ∫ u, A u p ∂directionTime) (μ.prod ν) ∧
    (∫ p, (∫ u, A u p ∂directionTime) ∂μ.prod ν) = ∫ p, g p ∂μ.prod ν := by
  let A (u : ℝ) (p : E × E) := g (p.1+(u*t) • p.2,p.2)
  have mSlice (z : E) : Measurable (fun x ↦ g (x,z)) :=
    mg.comp (measurable_id.prodMk measurable_const)
  have mA : Measurable (fun p : ℝ × (E×E) ↦ A p.1 p.2) := mg.comp
    (((measurable_fst.comp measurable_snd).add
      ((measurable_fst.mul_const t).smul (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  have mAu (u : ℝ) : Measurable (A u) :=
    mA.comp (measurable_const.prodMk measurable_id)
  have shiftNorm (u : ℝ) (z : E) :
      (∫ x, ‖A u (x,z)‖ ∂μ) = ∫ x, ‖g (x,z)‖ ∂μ :=
    integral_add_right_eq_self (fun x : E ↦ ‖g (x,z)‖) ((u*t) • z)
  have intAu (u : ℝ) : Integrable (A u) (μ.prod ν) := by
    apply (integrable_prod_iff' (mAu u).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ig.prod_left_ae] with z hz
      exact ((measurePreserving_add_right μ ((u*t) • z)).integrable_comp
        (mSlice z).aestronglyMeasurable).2 hz
    · simpa only [shiftNorm] using ((integrable_prod_iff' mg.aestronglyMeasurable).mp ig).2
  have shift (u : ℝ) : (∫ p, A u p ∂μ.prod ν) = ∫ p, g p ∂μ.prod ν := by
    rw [integral_prod_symm _ (intAu u), integral_prod_symm _ ig]
    exact integral_congr_ae (Eventually.of_forall fun z ↦
      integral_add_right_eq_self (fun x : E ↦ g (x,z)) ((u*t) • z))
  have intAll : Integrable (fun p : ℝ × (E×E) ↦ A p.1 p.2) (directionTime.prod (μ.prod ν)) := by
    apply (integrable_prod_iff mA.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall intAu,?_⟩
    have H (u : ℝ) : (∫ p, ‖A u p‖ ∂μ.prod ν) = ∫ p, g p ∂μ.prod ν := by
      calc
        _ = ∫ p, A u p ∂μ.prod ν := integral_congr_ae (ae_of_all _ fun p ↦
          Real.norm_of_nonneg (nn _))
        _ = _ := shift u
    simp only [H]
    exact integrable_const _
  change Integrable (fun p : E×E ↦ ∫ u, A u p ∂directionTime) (μ.prod ν) ∧
    (∫ p : E×E, (∫ u, A u p ∂directionTime) ∂μ.prod ν) = _
  have I : Integrable (Function.uncurry (fun p u ↦ A u p)) ((μ.prod ν).prod directionTime) := intAll.swap
  refine ⟨I.integral_prod_left,?_⟩
  rw [integral_integral_swap I]
  simp [shift, measureReal_def]

#print axioms integral_directional_average
end
end WassersteinHarmonicMapUniqueness
