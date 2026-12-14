import MathProofs.SequentialShiftedStateJetW35
import MathProofs.SequentialGaussianShiftState

open scoped Topology
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3000000

def halfStateWindow : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))

private theorem halfStateWindow_time :
    ∀ᵐ p ∂halfStateWindow, p.1 ∈ Ioc (0:ℝ) 1 := by
  have h : ∀ᵐ p ∂halfStateWindow, p ∈ Ioc (0:ℝ) 1 ×ˢ (univ : Set ℝ) := by
    unfold halfStateWindow
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod MeasurableSet.univ)).2
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with u hu
    exact Eventually.of_forall (fun z ↦ ⟨hu,mem_univ z⟩)
  exact h.mono (fun _ hp ↦ hp.1)

def negShiftStateDensity (a b w : ℝ) (p : ℝ × ℝ) : ℝ :=
  phi p.2*(negShiftStateJet a b w p.1 p.2 + negShiftStateJet a b w p.1 (-p.2))

theorem continuous_negShiftStateJet (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ negShiftStateJet a b w p.1 p.2) := by
  let T := fun p : ℝ × ℝ ↦ p.2+a*p.1
  let L := fun p : ℝ × ℝ ↦ gapLikelihood b p.1 (T p)
  let S := fun p : ℝ × ℝ ↦ gapLikelihoodOdd b p.1 (T p)
  let M := fun p : ℝ × ℝ ↦ gapMix w (L p)
  let U := fun p : ℝ × ℝ ↦ riskMixRatio b w p.1 (T p)
  let P := fun p : ℝ × ℝ ↦ riskMixPositive b w p.1 (T p)
  have hT : Continuous T := by unfold T; fun_prop
  have hL : Continuous L := by unfold L gapLikelihood; fun_prop
  have hS : Continuous S := by unfold S gapLikelihoodOdd; fun_prop
  have hM : Continuous M := by unfold M gapMix; fun_prop
  have hM₀ (p : ℝ × ℝ) : M p ≠ 0 := (gapMix_pos hw (gapLikelihood_pos b p.1 (T p))).ne'
  have hU : Continuous U := (continuous_const.mul hS).div hM hM₀
  have hP : Continuous P := (continuous_const.mul hL).div hM hM₀
  change Continuous (fun p : ℝ × ℝ ↦ b*p.1^3*(1-U p)*(P p-(U p)^2))
  fun_prop

private theorem continuous_negShiftStateDensity (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (negShiftStateDensity a b w) := by
  have hs := continuous_negShiftStateJet a b w hw
  have hp : Continuous phi := by unfold phi; fun_prop
  exact (hp.comp continuous_snd).mul (hs.add (hs.comp
    (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ (p.1,-p.2)))))

theorem shiftStateKernel_hasDerivAt (a b w u z : ℝ) (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ shiftStateKernel x b w u z) (-negShiftStateDensity a b w (u,z)) a := by
  have h₁ := shiftedStateLoss_hasDerivAt (a:=a) (b:=b) (z:=z) hu hw
  have h₂ := shiftedStateLoss_hasDerivAt (a:=a) (b:=b) (z:=-z) hu hw
  convert ((h₁.add h₂).const_mul (phi z)) using 1
  · funext x
    simp only [shiftStateKernel,Pi.add_apply]
    ring
  · simp only [negShiftStateDensity]
    ring

private theorem phiWindow_integrable (C : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ C*phi p.2) halfStateWindow := by
  unfold halfStateWindow
  exact (integrable_const (μ:=volume.restrict (Ioc (0:ℝ) 1)) C).mul_prod integrable_phi.restrict

private theorem shiftStateKernel_window_integrable (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Integrable (fun p : ℝ × ℝ ↦ shiftStateKernel a b w p.1 p.2) halfStateWindow := by
  apply (phiWindow_integrable 4).mono' (continuous_shiftStateKernel a b w hw).aestronglyMeasurable
  filter_upwards [halfStateWindow_time] with p hp
  have hB := shiftStateKernel_pointwise (a:=a) (b:=b) (z:=p.2) hw ⟨hp.1.le,hp.2⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg hB.1] using hB.2

theorem negShiftStateDensity_le (a b w : ℝ) (hb : 0 ≤ b) (p : ℝ × ℝ)
    (hu : p.1 ∈ Icc (0:ℝ) 1) (hw : w ∈ Ioo 0 1) :
    negShiftStateDensity a b w p ∈ Icc 0 (4*b*phi p.2) := by
  have h₁ := negShiftStateJet_bounds (a:=a) (z:=p.2) hb hu.1 hw
  have h₂ := negShiftStateJet_bounds (a:=a) (z:=-p.2) hb hu.1 hw
  have hu' : p.1^3 ≤ 1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 3
  have hu'' := mul_le_mul_of_nonneg_left hu' hb
  unfold negShiftStateDensity
  exact ⟨mul_nonneg (phi_pos _).le (add_nonneg h₁.1 h₂.1), by
    have h := mul_le_mul_of_nonneg_left (by linarith only [h₁.2,h₂.2,hu''] :
      negShiftStateJet a b w p.1 p.2 + negShiftStateJet a b w p.1 (-p.2) ≤ 4*b) (phi_pos p.2).le
    exact h.trans_eq (by ring)⟩

/-- The full half-line derivative is minus an expectation of a nonnegative
density, so a compact lower bound on that density can discard all tails. -/
theorem saddleStateError_hasDerivAt_shift (a b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ saddleStateError x b w)
      (∫ p, -negShiftStateDensity a b w p ∂halfStateWindow) a := by
  have heq : (fun x ↦ saddleStateError x b w) =
      (fun x ↦ ∫ p : ℝ × ℝ, shiftStateKernel x b w p.1 p.2 ∂halfStateWindow) := by
    funext x
    rw [saddleStateError_shift_fold x b w hw,intervalIntegral.integral_of_le zero_le_one]
    exact (integral_prod _ (shiftStateKernel_window_integrable x b w hw)).symm
  rw [heq]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=halfStateWindow)
    (bound:=fun p : ℝ × ℝ ↦ (4*b)*phi p.2)
    (ε:=(1:ℝ)) (by norm_num)
    (Eventually.of_forall fun x ↦ (continuous_shiftStateKernel x b w hw).aestronglyMeasurable)
    (shiftStateKernel_window_integrable a b w hw)
    (continuous_negShiftStateDensity a b w hw).neg.aestronglyMeasurable
    ?_ (phiWindow_integrable (4*b)) ?_).2
  · filter_upwards [halfStateWindow_time] with p hp x _
    have h := negShiftStateDensity_le x b w hb p ⟨hp.1.le,hp.2⟩ hw
    simpa only [Real.norm_eq_abs,abs_neg,abs_of_nonneg h.1] using h.2
  · filter_upwards [halfStateWindow_time] with p hp x _
    exact shiftStateKernel_hasDerivAt x b w p.1 p.2 hp.1.le hw

#print axioms saddleStateError_hasDerivAt_shift
end
end MathProofs.SequentialRobustLearning
