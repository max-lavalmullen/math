import MathProofs.SequentialGapEntropyStripW33
import MathProofs.SequentialGapEntropyCutoffW33
import MathProofs.SequentialGaussianGapWeightTransfer

open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

private theorem terminal_tail_ten {b w : ℝ} (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hw₀ : 10/21 ≤ w) :
    |(J b b w - J 0 b w) -
      (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..10, gapWeightKernel b w u z)| ≤ (1:ℝ)/10^9 := by
  let f := fun p : ℝ × ℝ ↦ gapWeightKernel b w p.1 p.2
  let U := Ioc (0:ℝ) 1
  let E := U ×ˢ Ioc (0:ℝ) 10
  let T := U ×ˢ Ioi (10:ℝ)
  let D := U ×ˢ Ioi (0:ℝ)
  have hE : E ⊆ D := prod_mono Subset.rfl Ioc_subset_Ioi_self
  have hT : T ⊆ D := prod_mono Subset.rfl (Ioi_subset_Ioi (by norm_num))
  have hD : D = E ∪ T := by
    ext p
    change p.1 ∈ U ∧ 0 < p.2 ↔ (p.1 ∈ U ∧ 0 < p.2 ∧ p.2 ≤ 10) ∨
      (p.1 ∈ U ∧ 10 < p.2)
    constructor
    · rintro ⟨hU,hz⟩
      exact (le_or_gt p.2 10).imp (fun hh ↦ ⟨hU,hz,hh⟩) (fun hh ↦ ⟨hU,hh⟩)
    · rintro (⟨hU,hz,_⟩ | ⟨hU,hz⟩)
      · exact ⟨hU,hz⟩
      · exact ⟨hU,(by norm_num : (0:ℝ) ≤ 10).trans_lt hz⟩
  have hdis : Disjoint E T :=
    Set.disjoint_left.mpr fun p hp hq ↦ (not_lt_of_ge hp.2.2) hq.2
  have hI : IntegrableOn f D := by
    change Integrable f (((volume : Measure ℝ).prod volume).restrict (U ×ˢ Ioi (0:ℝ)))
    rw [← Measure.prod_restrict]
    exact gapWeightWindow_integrable b w hw
  have hR : (∫ p in E, f p) = ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..10, gapWeightKernel b w u z := by
    have hh := hI.mono_set hE
    change Integrable f (((volume : Measure ℝ).prod volume).restrict (U ×ˢ Ioc (0:ℝ) 10)) at hh
    rw [←Measure.prod_restrict] at hh
    change (∫ p in U ×ˢ Ioc (0:ℝ) 10, f p ∂((volume : Measure ℝ).prod volume)) = _
    rw [←Measure.prod_restrict,integral_prod _ hh,
      intervalIntegral.integral_of_le zero_le_one]
    simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 10)]
    rfl
  have hJ : (∫ p in D, f p) = J b b w - J 0 b w := by
    change (∫ p in U ×ˢ Ioi (0:ℝ), f p ∂((volume : Measure ℝ).prod volume)) = _
    rw [←Measure.prod_restrict]
    exact gapWeightWindow_integral b w hw
  rw [←hR,←hJ,hD,setIntegral_union hdis (measurableSet_Ioc.prod measurableSet_Ioi)
    (hI.mono_set hE) (hI.mono_set hT),add_sub_cancel_left]
  let g := fun p : ℝ × ℝ ↦ (3/2:ℝ)*phi p.2
  have hG : IntegrableOn g T := by
    change Integrable g (((volume : Measure ℝ).prod volume).restrict (U ×ˢ Ioi (10:ℝ)))
    rw [←Measure.prod_restrict]
    have hA : Integrable (fun _ : ℝ ↦ (1:ℝ)) (volume.restrict U) := integrable_const _
    have hB : Integrable (fun z ↦ (3/2:ℝ)*phi z) (volume.restrict (Ioi (10:ℝ))) :=
      (integrable_phi.const_mul (3/2)).restrict
    simpa only [g,one_mul] using hA.mul_prod hB
  have hn : ∀ᵐ p ∂volume.restrict T, ‖f p‖ ≤ g p := by
    have hTm : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Ioi
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) hTm] with p hp
    exact (show |f p| ≤ g p from factoredGap_kernel_tail_bound hb hw hw₀
      ⟨hp.1.1.le,hp.1.2⟩ ((by norm_num : (6:ℝ) ≤ 10).trans hp.2.le))
  have hh := norm_integral_le_of_norm_le hG hn
  rw [Real.norm_eq_abs] at hh
  apply hh.trans
  have hv : (volume : Measure ℝ).real U = 1 := by
    simp [U,Measure.real,Real.volume_Ioc]
  change (∫ p in U ×ˢ Ioi (10:ℝ), g p ∂((volume : Measure ℝ).prod volume)) ≤ _
  have hsplit := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun _ : ℝ ↦ (1:ℝ)) (fun z : ℝ ↦ (3/2:ℝ)*phi z) U (Ioi (10:ℝ))
  simp only [one_mul] at hsplit
  change (∫ p in U ×ˢ Ioi (10:ℝ), (3/2:ℝ)*phi p.2 ∂((volume : Measure ℝ).prod volume)) ≤ _
  rw [hsplit,integral_const,
    show ((volume : Measure ℝ).restrict U).real Set.univ = 1 by
      simpa only [Measure.real,Measure.restrict_apply_univ] using hv,
    smul_eq_mul,one_mul,integral_const_mul]
  simp only [one_mul]
  calc
    _ ≤ (3/2:ℝ)*(phi 10/10) := mul_le_mul_of_nonneg_left (integral_phi_tail_tangent (by norm_num)) (by norm_num)
    _ ≤ (3/2:ℝ)*(Real.exp (-50)/10) := by
      have hr : 1 ≤ Real.sqrt (2*Real.pi) := by
        simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
      apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right _ (by norm_num)) (by norm_num)
      unfold phi
      convert div_le_self (Real.exp_nonneg (-50)) hr using 2 <;> norm_num
    _ ≤ (3/2:ℝ)*(Real.exp (-27)/10) := by gcongr; norm_num
    _ ≤ (3/2:ℝ)*((3/8:ℝ)^27/10) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by simpa only [Nat.cast_ofNat] using exp_neg_le_three_eighths_pow 27)
        (by norm_num : (0:ℝ) ≤ 10)) (by norm_num)
    _ ≤ _ := by norm_num

/-- A certified one-dimensional entropy reduction at observation cutoff 10.
Both errors (physical Gaussian tail and entropy boundary flux) are explicit. -/
theorem gapEntropy_at_ten_error {b w : ℝ} (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hw₀ : 10/21 ≤ w) (hw₁ : w ≤ 1/2) :
    |b^2 * (J b b w - J 0 b w) -
      ∫ z in (0:ℝ)..10, gapEntropyDensity b w 1 z| ≤ (8:ℝ)/10^9 := by
  let Q : ℝ := ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..10, gapWeightKernel b w u z
  let C : ℝ := ∫ u in (0:ℝ)..1, gapEntropyFlux b w u 10
  let H : ℝ := ∫ z in (0:ℝ)..10, gapEntropyDensity b w 1 z
  have hT := terminal_tail_ten hb hw hw₀
  change |(J b b w - J 0 b w) - Q| ≤ _ at hT
  have hF : |C| ≤ (1:ℝ)/10^9 := by
    rw [←Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun u ↦ gapEntropyFlux b w u 10) (C := (1:ℝ)/10^9) (fun u hu ↦ by
        rw [uIoc_of_le zero_le_one] at hu
        simpa only [Real.norm_eq_abs] using gapEntropyFlux_at_ten hb hw hw₁ ⟨hu.1.le,hu.2⟩)
    simpa [C] using h
  have hEq : b^2*Q = H + b*C := gapEntropy_strip_identity hw (by norm_num)
  have hS : b^2 ≤ (9/4:ℝ)^2 := pow_le_pow_left₀ hb.1 hb.2 2
  change |b^2 * (J b b w - J 0 b w) - H| ≤ _
  rw [show b^2*(J b b w - J 0 b w) - H = b^2*((J b b w - J 0 b w)-Q)+b*C by
    linarith only [hEq,show b^2*((J b b w-J 0 b w)-Q) = b^2*(J b b w-J 0 b w)-b^2*Q by ring]]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hb.1]
  have ht := mul_le_mul hS hT (abs_nonneg _) (by norm_num)
  have hf := mul_le_mul hb.2 hF (abs_nonneg _) (by norm_num)
  linarith only [ht,hf]

#print axioms gapEntropy_at_ten_error
end
end MathProofs.SequentialRobustLearning
