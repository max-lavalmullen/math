import MathProofs.WassersteinHarmonicMapUniqueness
import Mathlib.Probability.Kernel.Composition.Prod

/-! The pushforward of the independent latent noise law is a genuine
measurable source kernel, with exactly the source marginal of the old
phase law and the zero-amplitude law unchanged. -/
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ}
def latentPhaseMap (b : Coord d → ℝ) (p : (Coord d × Coord q) × Coord q) : Coord d × Coord q :=
  (p.1.1,p.1.2+b p.1.1 • p.2)

def latentKernelMap (b : Coord d → ℝ) (p : Coord d × (Coord q × Coord q)) : Coord q :=
  p.2.1 + b p.1 • p.2.2

theorem latentPhaseMap_measurable {b : Coord d → ℝ} (hb : Measurable b) :
    Measurable (latentPhaseMap (q := q) b) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).add ((hb.comp (measurable_fst.comp measurable_fst)).smul measurable_snd))

theorem latentKernelMap_measurable {b : Coord d → ℝ} (hb : Measurable b) :
    Measurable (latentKernelMap (q := q) b) :=
  (measurable_fst.comp measurable_snd).add ((hb.comp measurable_fst).smul (measurable_snd.comp measurable_snd))

def latentHeatKernel (b : Coord d → ℝ) (κ : Kernel (Coord d) (Coord q))
    (ν : Measure (Coord q)) : Kernel (Coord d) (Coord q) :=
  (Kernel.deterministic id measurable_id ×ₖ (κ ×ₖ Kernel.const _ ν)).map (latentKernelMap b)

theorem latentHeatKernel_markov {b : Coord d → ℝ} (hb : Measurable b)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    (ν : Measure (Coord q)) [IsProbabilityMeasure ν] :
    IsMarkovKernel (latentHeatKernel b κ ν) := by
  exact Kernel.IsMarkovKernel.map _ (latentKernelMap_measurable hb)

theorem latentHeatKernel_apply {b : Coord d → ℝ} (hb : Measurable b)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ] (ν : Measure (Coord q))
    [IsProbabilityMeasure ν] (x : Coord d) :
    latentHeatKernel b κ ν x = ((κ x).prod ν).map (fun p ↦ p.1 + b x • p.2) := by
  rw [latentHeatKernel,Kernel.map_apply _ (latentKernelMap_measurable hb),
    Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, Kernel.deterministic_apply,
    Measure.dirac_prod, Measure.map_map (latentKernelMap_measurable hb) measurable_prodMk_left]
  rfl

theorem latentHeatKernel_apply_zero {b : Coord d → ℝ} (hb : Measurable b)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ] (ν : Measure (Coord q))
    [IsProbabilityMeasure ν] (x : Coord d) (hx : b x = 0) :
    latentHeatKernel b κ ν x = κ x := by
  rw [latentHeatKernel_apply hb, hx]
  simpa only [zero_smul, add_zero, measure_univ, one_smul] using
    (Measure.map_fst_prod (μ := κ x) (ν := ν))

theorem latentHeatKernel_phase_map {b : Coord d → ℝ} (hb : Measurable b)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ] (ν : Measure (Coord q))
    [IsProbabilityMeasure ν] (Ω : Set (Coord d)) :
    phaseMeasure Ω (latentHeatKernel b κ ν) =
      ((phaseMeasure Ω κ).prod ν).map (latentPhaseMap (q := q) b) := by
  haveI := latentHeatKernel_markov hb κ ν
  have mapMe := latentPhaseMap_measurable (q := q) hb
  ext s hs
  rw [phaseMeasure, Measure.compProd_apply hs, Measure.map_apply mapMe hs,
    Measure.prod_apply (mapMe hs)]
  have HM : Measurable (fun a : Coord d × Coord q ↦ ν (Prod.mk a ⁻¹' (latentPhaseMap b ⁻¹' s))) := by
    simpa using (Kernel.measurable_kernel_prodMk_left (κ := Kernel.const _ ν) (mapMe hs))
  rw [show (∫⁻ a : Coord d × Coord q, ν (Prod.mk a ⁻¹' (latentPhaseMap b ⁻¹' s))
      ∂phaseMeasure Ω κ) = _ from Measure.lintegral_compProd HM]
  apply lintegral_congr
  intro x
  have ht : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  rw [latentHeatKernel_apply hb, Measure.map_apply (measurable_fst.add (measurable_const.smul measurable_snd)) ht,
    Measure.prod_apply ((measurable_fst.add (measurable_const.smul measurable_snd)) ht)]
  rfl

#print axioms latentHeatKernel_phase_map
#print axioms latentHeatKernel_apply_zero
end
end WassersteinHarmonicMapUniqueness
