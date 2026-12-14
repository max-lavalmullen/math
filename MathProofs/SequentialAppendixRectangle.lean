import MathProofs.SequentialAppendixDiskModulus
import MathProofs.SequentialTensorQuadrature

/-! Certified quadrature discretization error on the actual Appendix
rectangle. Node evaluation by enclosing exponential expressions is separate. -/
open scoped Topology BigOperators NNReal
open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

theorem continuous_realAppendixKernel (i : Fin 4) (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ realAppendixKernel i a b w p.1 p.2) := by
  have hS : Continuous (fun p : ℝ × ℝ ↦ saddleForecast b w (p.1^2) p.2) := by
    unfold saddleForecast
    refine Continuous.div (by fun_prop) (by fun_prop) (fun p ↦ ?_)
    have h : 0 ≤ (1-w)/w*Real.exp (b^2*p.1^2/2) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
    linarith [Real.cosh_pos (b*Real.sqrt (p.1^2)*p.2)]
  have hT : Continuous Real.tanh := by
    rw [show Real.tanh = (fun z : ℝ ↦ Real.sinh z / Real.cosh z) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun z ↦ (Real.cosh_pos z).ne')
  have hP : Continuous phi := by unfold phi; fun_prop
  unfold realAppendixKernel
  split_ifs with hi
  · unfold positiveLossJet
    split_ifs <;> simp only [lossJet₀,lossJet₁,lossJet₂,observationJet₀,observationJet₁,observationJet₂,
      shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,oracleJet₁,oracleJet₂] <;>
      fun_prop (disch := first | positivity | intro p; positivity)
  · unfold appendixStateKernel
    fun_prop

theorem timePanelCenter_mem {j : ℕ} (hj : j < 112) :
    panelCenter 0 1 112 j ∈ Icc (0:ℝ) 1 := by
  simpa using panelNode_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 112) hj
    (x := 0) (by norm_num)

theorem observationPanelCenter_mem {j : ℕ} (hj : j < 128) :
    panelCenter 0 14 128 j ∈ Icc (0:ℝ) 14 := by
  simpa using panelNode_mem (by norm_num : (0:ℝ) ≤ 14) (by decide : 0 < 128) hj
    (x := 0) (by norm_num)

theorem realAppendix_time_panel_extension {a b w y : ℝ} (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4)
    (hw : w ∈ Ioo 0 1) (hy : y ∈ Icc 0 14) (i : Fin 4) {j : ℕ} (hj : j < 112) :
    HasPanelExtension (fun x ↦ realAppendixKernel i a b w x y)
      (panelCenter 0 1 112 j) (panelStep 0 1 112/2) (appendixKernelModulus i) := by
  let x := panelCenter 0 1 112 j
  let F := fun t : ℂ ↦ complexAppendixKernel i a b w t (y:ℂ)
  have hx : x ∈ Icc (0:ℝ) 1 := timePanelCenter_mem hj
  refine ⟨1/100,F,by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro u hu
    have hd := appendixDisk_time hx hy (Metric.closure_ball_subset_closedBall hu)
    exact (differentiableAt_complexAppendixKernel i differentiableAt_id (differentiableAt_const _)
      (appendixDisk_forecast_denominator hb hw hd)
      (complex_cosh_nonzero_of_im (appendixDisk_arg_im ha hd))).differentiableWithinAt
  · intro u hu
    exact appendixDisk_kernel_norm ha hb hw i (appendixDisk_time hx hy (Metric.sphere_subset_closedBall hu))
  · intro s hs
    have hL := (panelPoint_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 112) hj.le).1
    rw [panelPoint_center] at hL
    have h := complexAppendixKernel_ofReal i a b w s y (hL.trans hs.1)
    simpa only [F,Complex.ofReal_re] using (congrArg Complex.re h).symm

theorem realAppendix_observation_panel_extension {a b w x : ℝ} (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4)
    (hw : w ∈ Ioo 0 1) (hx : x ∈ Icc 0 1) (i : Fin 4) {j : ℕ} (hj : j < 128) :
    HasPanelExtension (fun y ↦ realAppendixKernel i a b w x y)
      (panelCenter 0 14 128 j) (panelStep 0 14 128/2) (appendixKernelModulus i) := by
  let y := panelCenter 0 14 128 j
  let F := fun t : ℂ ↦ complexAppendixKernel i a b w (x:ℂ) t
  have hy : y ∈ Icc (0:ℝ) 14 := observationPanelCenter_mem hj
  refine ⟨1/8,F,by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    have hd := appendixDisk_observation hx hy (Metric.closure_ball_subset_closedBall hz)
    exact (differentiableAt_complexAppendixKernel i (differentiableAt_const _) differentiableAt_id
      (appendixDisk_forecast_denominator hb hw hd)
      (complex_cosh_nonzero_of_im (appendixDisk_arg_im ha hd))).differentiableWithinAt
  · intro z hz
    exact appendixDisk_kernel_norm ha hb hw i (appendixDisk_observation hx hy (Metric.sphere_subset_closedBall hz))
  · intro s _
    have h := complexAppendixKernel_ofReal i a b w x s hx.1
    simpa only [F,Complex.ofReal_re] using (congrArg Complex.re h).symm

def appendixRectRule (i : Fin 4) (a b w : ℝ) : ℝ :=
  compositePanelRule 0 1 112 (fun u ↦ compositePanelRule 0 14 128 (fun z ↦ realAppendixKernel i a b w u z))

theorem appendixRectRule_error (i : Fin 4) {a b w : ℝ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    |(∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..14, realAppendixKernel i a b w u z) -
        appendixRectRule i a b w| ≤ (14:ℝ)*appendixKernelModulus i/10^13 := by
  have h := tensorPanelRule_error (a := 0) (b := 1) (c := 0) (d := 14) (nx := 112) (ny := 128)
    (Mx := appendixKernelModulus i) (My := appendixKernelModulus i)
    (by norm_num) (by norm_num) (appendixKernelModulus_nonneg i) (appendixKernelModulus_nonneg i)
    (by decide) (by decide) (continuous_realAppendixKernel i a b w hw)
    (fun _ hy _ hj ↦ realAppendix_time_panel_extension ha hb hw hy i hj)
    (fun _ hx _ hj ↦ realAppendix_observation_panel_extension ha hb hw hx i hj)
  convert h using 1 <;> simp [appendixRectRule] <;> ring

#print axioms appendixRectRule_error
end
end MathProofs.SequentialRobustLearning
