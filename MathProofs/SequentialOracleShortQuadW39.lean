import MathProofs.SequentialOracleShortDiskW39
import MathProofs.SequentialShiftTensorRuleW38
open scoped Topology NNReal
open Set Complex MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

def oracleShortRuleW39 (a : ℝ) : ℝ :=
  compositePanelRule 0 6 16 (oracleSechDensity a)

def oraclePrefixRuleW39 (a : ℝ) : ℝ :=
  compositePanelRule 0 1 18 (fun u ↦ compositePanelRule 0 6 16 (oraclePrefixNormW39 a u))

private theorem imag_of_near_real_w39 {z : ℂ} {c r : ℝ} (h : z ∈ Metric.closedBall (c:ℂ) r) :
    |z.im| ≤ r := by
  have hn := Complex.abs_im_le_norm (z-(c:ℂ))
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hn
  rw [Metric.mem_closedBall,dist_eq_norm] at h
  exact hn.trans h

private theorem norm_of_near_real_w39 {z : ℂ} {c r C : ℝ}
    (h : z ∈ Metric.closedBall (c:ℂ) r) (hC : |c| ≤ C) :
    ‖z‖ ≤ C+r := by
  have ht := norm_add_le (z-(c:ℂ)) (c:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at ht
  rw [Metric.mem_closedBall,dist_eq_norm] at h
  linarith only [ht,h,hC]

private theorem oraclePrefixNorm_continuous_w39 (a : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ oraclePrefixNormW39 a p.1 p.2) := by
  have h := continuous_oracleSech_w39.comp (by fun_prop : Continuous (fun p : ℝ×ℝ ↦ (a*p.1,p.2)))
  exact (by unfold oraclePrefixNormW39; fun_prop (disch := first | assumption | norm_num))

private theorem hasOracleObs_w39 {a : ℝ} (ha : |a| ≤ 11/4) {j : ℕ} (_ : j < 16) :
    HasShiftPanelExtensionW38 (oracleSechDensity a)
      (panelCenter 0 6 16 j) (panelStep 0 6 16/2) 16 := by
  let c := panelCenter 0 6 16 j
  have geo {z : ℂ} (hz : z ∈ Metric.closedBall (c:ℂ) (1/3)) :
      |z.im| ≤ 2/5 ∧ |((a:ℂ)*z).im| ≤ 1 := by
    have hI := imag_of_near_real_w39 hz
    refine ⟨hI.trans (by norm_num),?_⟩
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
    exact (mul_le_mul ha hI (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 11/4)).trans (by norm_num)
  refine ⟨1/3,(fun z ↦ complexOracleSechW39 a z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (differentiableAt_complexOracleSech_w39 (differentiableAt_const (a:ℂ))
      differentiableAt_id (geo (Metric.closure_ball_subset_closedBall hz)).2).differentiableWithinAt
  · intro z hz
    obtain ⟨hz₀,hz₁⟩ := geo (Metric.sphere_subset_closedBall hz)
    exact complexOracleSech_norm_w39 (by simp) hz₀ hz₁
  · intro z _
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexOracleSech_ofReal_w39 a z)).symm

private theorem hasOraclePrefixTime_w39 {a z : ℝ} (ha : |a| ≤ 11/4)
    (hz : z ∈ Icc 0 6) {j : ℕ} (hj : j < 18) :
    HasShiftPanelExtensionW38 (fun u ↦ oraclePrefixNormW39 a u z)
      (panelCenter 0 1 18 j) (panelStep 0 1 18/2) 2200 := by
  let c := panelCenter 0 1 18 j
  have hc : c ∈ Icc (0:ℝ) 1 := by
    simpa [c] using panelNode_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 18) hj
      (x := 0) (by norm_num)
  have geo {u : ℂ} (hu : u ∈ Metric.closedBall (c:ℂ) (1/20)) :
      ‖u‖ ≤ 21/20 ∧ |((a:ℂ)*u).im| ≤ 1 ∧ |((a:ℂ)*u*(z:ℂ)).im| ≤ 1 := by
    have hI := imag_of_near_real_w39 hu
    have hc' : |c| ≤ 1 := by simpa only [abs_of_nonneg hc.1] using hc.2
    have hAU : |((a:ℂ)*u).im| ≤ 11/80 := by
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
      exact (mul_le_mul ha hI (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 11/4)).trans_eq (by norm_num)
    refine ⟨(norm_of_near_real_w39 hu hc').trans_eq (by norm_num), hAU.trans (by norm_num),?_⟩
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,
      abs_of_nonneg hz.1]
    exact (mul_le_mul hAU hz.2 hz.1 (by norm_num : (0:ℝ) ≤ 11/80)).trans (by norm_num)
  refine ⟨1/20,(fun u ↦ complexOraclePrefixNormW39 a u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro u hu
    exact (differentiableAt_complexOraclePrefixNorm_w39 a differentiableAt_id
      (differentiableAt_const (z:ℂ)) (geo (Metric.closure_ball_subset_closedBall hu)).2.2).differentiableWithinAt
  · intro u hu
    obtain ⟨hu₁,hu₂,hu₃⟩ := geo (Metric.sphere_subset_closedBall hu)
    exact complexOraclePrefixNorm_norm_w39 ha hu₁ hu₂ (by norm_num) hu₃
  · intro u _
    simpa only [Complex.ofReal_re] using (congrArg Complex.re
      (complexOraclePrefixNorm_ofReal_w39 a u z)).symm

private theorem hasOraclePrefixObs_w39 {a u : ℝ} (ha : |a| ≤ 11/4)
    (hu : u ∈ Icc 0 1) {j : ℕ} (_ : j < 16) :
    HasShiftPanelExtensionW38 (oraclePrefixNormW39 a u)
      (panelCenter 0 6 16 j) (panelStep 0 6 16/2) 2200 := by
  let c := panelCenter 0 6 16 j
  have geo {z : ℂ} (hz : z ∈ Metric.closedBall (c:ℂ) (1/3)) :
      |z.im| ≤ 2/5 ∧ |((a:ℂ)*(u:ℂ)*z).im| ≤ 1 := by
    have hI := imag_of_near_real_w39 hz
    have hAU : |a*u| ≤ 11/4 := by
      rw [abs_mul,abs_of_nonneg hu.1]
      exact (mul_le_mul ha hu.2 hu.1 (by norm_num : (0:ℝ) ≤ 11/4)).trans_eq (by ring)
    refine ⟨hI.trans (by norm_num),?_⟩
    rw [show (a:ℂ)*(u:ℂ)=((a*u:ℝ):ℂ) by push_cast; rfl]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
    rw [← abs_mul a u]
    exact (mul_le_mul hAU hI (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 11/4)).trans
      (by norm_num : (11/4:ℝ)*(1/3) ≤ 1)
  refine ⟨1/3,(fun z ↦ complexOraclePrefixNormW39 a u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (differentiableAt_complexOraclePrefixNorm_w39 a (differentiableAt_const (u:ℂ))
      differentiableAt_id (geo (Metric.closure_ball_subset_closedBall hz)).2).differentiableWithinAt
  · intro z hz
    obtain ⟨hz₀,hz₁⟩ := geo (Metric.sphere_subset_closedBall hz)
    refine complexOraclePrefixNorm_norm_w39 ha ?_ ?_ hz₀ hz₁
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
      exact hu.2.trans (by norm_num)
    · simp [←Complex.ofReal_mul]
  · intro z _
    simpa only [Complex.ofReal_re] using (congrArg Complex.re
      (complexOraclePrefixNorm_ofReal_w39 a u z)).symm

private theorem oraclePrefixShort_norm_w39 {a : ℝ} (ha : a ≠ 0) :
    oraclePrefixShortW39 a = ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, oraclePrefixNormW39 a u z := by
  let f := fun t : ℝ ↦ 2*t^3*oracleShortW39 t
  calc
    oraclePrefixShortW39 a = (∫ t in (0:ℝ)..(1*a), f t) := by simp [oraclePrefixShortW39,f]
    _ = a*(∫ u in (0:ℝ)..1, f (a*u)) := by
      have h := intervalIntegral.integral_comp_mul_left (f:=f) (a:=(0:ℝ)) (b:=1) ha
      simp only [mul_zero,mul_one,smul_eq_mul] at h ⊢
      calc
        _ = a*(a⁻¹*(∫ u in (0:ℝ)..a, f u)) := by field_simp [ha]
        _ = _ := by rw [h]
    _ = _ := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      change a*f (a*u) = ∫ z in (0:ℝ)..6, 2*a^4*u^3*oracleSechDensity (a*u) z
      rw [intervalIntegral.integral_const_mul]
      change a*(2*(a*u)^3*oracleShortW39 (a*u)) = _
      unfold oracleShortW39
      ring

theorem oracleH_bounded_by_short_rule_w39 {a : ℝ} (ha : |a| ≤ 11/4) :
    oracleH a ≤ oracleShortRuleW39 a+52/10^9 := by
  have hC := continuous_oracleSech_w39.comp (continuous_const.prodMk continuous_id :
    Continuous (fun z : ℝ ↦ (a,z)))
  have H := compositePanelRule_error_shiftW38 (a:=0) (b:=6) (n:=16) (M:=16)
    (g:=oracleSechDensity a) (by norm_num) (by norm_num) (by decide) hC (fun _ hj ↦ hasOracleObs_w39 ha hj)
  have B := (oracleShort_comparison_w39 a).2
  have E := (abs_le.mp H).2
  unfold oracleShortRuleW39 oracleShortW39 at *
  norm_num at E
  linarith only [B,E]

theorem oraclePrefix_bounded_by_short_rule_w39 {a : ℝ} (ha : 0 < a) (hA : |a| ≤ 11/4) :
    oraclePrefixRuleW39 a-132/10^7 ≤ oracleSlopePrefix a := by
  have H := tensorPanelRule_error_shiftW38 (a:=0) (b:=1) (c:=0) (d:=6) (nx:=18) (ny:=16)
    (Mx:=2200) (My:=2200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (oraclePrefixNorm_continuous_w39 a)
    (fun _ hz _ hj ↦ hasOraclePrefixTime_w39 hA hz hj)
    (fun _ hu _ hj ↦ hasOraclePrefixObs_w39 hA hu hj)
  have E := (abs_le.mp H).1
  have B := oraclePrefixShort_le_w39 ha.le
  rw [oraclePrefixShort_norm_w39 ha.ne'] at B
  unfold oraclePrefixRuleW39
  norm_num at E
  linarith only [E,B]

theorem oracleH_lower_by_short_rule_w39 {a : ℝ} (ha : |a| ≤ 11/4) :
    oracleShortRuleW39 a-48/10^9 ≤ oracleH a := by
  have hC := continuous_oracleSech_w39.comp (continuous_const.prodMk continuous_id :
    Continuous (fun z : ℝ ↦ (a,z)))
  have H := compositePanelRule_error_shiftW38 (a:=0) (b:=6) (n:=16) (M:=16)
    (g:=oracleSechDensity a) (by norm_num) (by norm_num) (by decide) hC (fun _ hj ↦ hasOracleObs_w39 ha hj)
  have B := (oracleShort_comparison_w39 a).1
  have E := (abs_le.mp H).1
  unfold oracleShortRuleW39 oracleShortW39 at *
  norm_num at E
  linarith only [B,E]

#print axioms oracleH_lower_by_short_rule_w39
#print axioms oracleH_bounded_by_short_rule_w39
#print axioms oraclePrefix_bounded_by_short_rule_w39
end
end MathProofs.SequentialRobustLearning
