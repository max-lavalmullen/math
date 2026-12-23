import MathProofs.WassersteinHeatNoiseMoments
import MathProofs.WassersteinGaussianLogScore

/-! L² control and exact moments of the latent and added-noise coordinates
under the joint Gaussian observation law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
variable (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]

abbrev gaussianObsJoint := observationJoint (gaussianHeatObservation s hs) μ

def gaussianNoiseScore (j : Fin q) (p : HeatCoord q × HeatCoord q) : ℝ :=
  ((2 * (s : ℝ))⁻¹) * (p.1 j - p.2 j)

theorem jointDisplacement_memLp (j : Fin q) :
    MemLp (fun p : HeatCoord q × HeatCoord q ↦ p.2 j - p.1 j) 2 (gaussianObsJoint hs μ) := by
  haveI := heatNoise_probability q hs
  let T : HeatCoord q × HeatCoord q → HeatCoord q × HeatCoord q :=
    fun p ↦ (p.1,p.2+p.1)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add measurable_fst)
  have HM : MeasurePreserving T (μ.prod (heatNoise q s)) (gaussianObsJoint hs μ) :=
    ⟨hT,(gaussian_joint_independent hs μ).symm⟩
  have h := (heatNoise_eval_memLp hs j).comp_measurePreserving
    (measurePreserving_snd (μ := μ) (ν := heatNoise q s))
  rw [← HM.map_eq]
  have hh : Measurable (fun p : HeatCoord q × HeatCoord q ↦ p.2 j - p.1 j) :=
    ((measurable_pi_apply j).comp measurable_snd).sub ((measurable_pi_apply j).comp measurable_fst)
  refine (memLp_map_measure_iff hh.aestronglyMeasurable hT.aemeasurable).mpr ?_
  simpa only [Function.comp_def, T, Pi.add_apply, add_sub_cancel_right] using h

theorem jointDisplacement_sq (j : Fin q) :
    (∫ p : HeatCoord q × HeatCoord q, (p.2 j - p.1 j)^2 ∂gaussianObsJoint hs μ) =
      2 * (s : ℝ) := by
  haveI := heatNoise_probability q hs
  let T : HeatCoord q × HeatCoord q → HeatCoord q × HeatCoord q :=
    fun p ↦ (p.1,p.2+p.1)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add measurable_fst)
  have HM : MeasurePreserving T (μ.prod (heatNoise q s)) (gaussianObsJoint hs μ) :=
    ⟨hT,(gaussian_joint_independent hs μ).symm⟩
  let P := measurePreserving_snd (μ := μ) (ν := heatNoise q s)
  have H₁ := integral_map (μ := μ.prod (heatNoise q s)) HM.measurable.aemeasurable
    (f := fun p : HeatCoord q × HeatCoord q ↦ (p.2 j - p.1 j)^2)
    ((((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply j).comp measurable_fst)).pow_const 2).aestronglyMeasurable
  rw [HM.map_eq] at H₁
  have H₂ := integral_map (μ := μ.prod (heatNoise q s)) P.measurable.aemeasurable (f := fun n : HeatCoord q ↦ (n j)^2)
    ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable
  rw [P.map_eq, heatNoise_eval_sq hs j] at H₂
  exact H₁.trans (by simpa only [T,Pi.add_apply,add_sub_cancel_right] using H₂.symm)

theorem jointLatent_memLp (j : Fin q) (h : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) :
    MemLp (fun p : HeatCoord q × HeatCoord q ↦ p.1 j) 2 (gaussianObsJoint hs μ) :=
  h.comp_measurePreserving ⟨measurable_fst,observationJoint_fst _ μ⟩

theorem jointObserved_memLp (j : Fin q) (h : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) :
    MemLp (fun p : HeatCoord q × HeatCoord q ↦ p.2 j) 2 (gaussianObsJoint hs μ) := by
  convert (jointDisplacement_memLp hs μ j).add (jointLatent_memLp hs μ j h) using 1
  funext p
  exact (sub_add_cancel (p.2 j) (p.1 j)).symm

theorem jointNoiseScore_memLp (j : Fin q) :
    MemLp (gaussianNoiseScore (s := s) j) 2 (gaussianObsJoint hs μ) := by
  convert (jointDisplacement_memLp hs μ j).neg.const_mul ((2 * (s : ℝ))⁻¹) using 1
  funext p
  change _ * (p.1 j - p.2 j) = _ * (-(p.2 j - p.1 j))
  rw [neg_sub]

theorem jointNoiseScore_sq (j : Fin q) :
    (∫ p, (gaussianNoiseScore (s := s) j p)^2 ∂gaussianObsJoint hs μ) =
      (2 * (s : ℝ))⁻¹ := by
  have hneg (p : HeatCoord q × HeatCoord q) : (p.1 j-p.2 j)^2 = (p.2 j-p.1 j)^2 := by ring
  simp only [gaussianNoiseScore,mul_pow,hneg,integral_const_mul,jointDisplacement_sq hs μ j]
  have hh : (2*(s:ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hs)
  field_simp; ring

#print axioms jointDisplacement_sq
#print axioms jointNoiseScore_sq
end
end WassersteinHarmonicMapUniqueness
