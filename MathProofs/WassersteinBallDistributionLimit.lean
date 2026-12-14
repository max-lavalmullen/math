import MathProofs.WassersteinDirectionalTestBall

/-! Once the smooth test's support stays inside the source, the moving
cutoffs disappear uniformly in the unit-ball directions. After transferring
the quotient onto the test, integrate the weak limit by exact isotropy. -/
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem movingDQ_test_eventually_eq {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (ψ : localSmoothTests Ω) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ sourceBall d, ∀ x : E,
      movingDQ Ω f t (z,x) * ψ.val x = scalarDQ f t x z * ψ.val x := by
  obtain ⟨r,hr,hu⟩ := ψ.property.2.1.exists_cthickening_subset_open hΩ ψ.property.2.2
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht z hz x
  by_cases hx : x ∈ tsupport ψ.val
  · have hz' : ‖z‖ ≤ 1 := by simpa [sourceBall, Metric.mem_closedBall] using hz
    have hh : x+t•z ∈ Metric.cthickening r (tsupport ψ.val) := by
      apply Metric.mem_cthickening_of_dist_le _ _ _ _ hx
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_right ht.1.le hz').trans ht.2.le
    have T : x ∈ scalarPairDomain Ω t z := ⟨ψ.property.2.2 hx, hu hh⟩
    exact congrArg (· * ψ.val x) (indicator_of_mem T _)
  · have e : ψ.val x = 0 := Function.notMem_support.mp (fun s ↦ hx (subset_tsupport _ s))
    simp [e]

theorem movingDQ_ball_distribution_limit {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : Measurable f) (mf : MemLp f 2 ℒ) (ψ : localSmoothTests Ω) (v : E) :
    Tendsto (fun t : ℝ ↦ ∫ p, movingDQ Ω f t p * ballTensorTest ψ.val v p
      ∂(ballDirections d).prod ℒ) (𝓝[>] 0)
      (𝓝 (-(lmtvCd d) * (∫ x, f x * fderiv ℝ ψ.val x v))) := by
  let ν := ballDirections d
  let G := gradient ψ.val
  have cp := ψ.property.2.1
  have sm := ψ.property.1
  have cG := (gradient_contDiff_supported sm cp).1
  have μG := smooth_gradient_l2 sm cp
  have IG : Integrable (fun x ↦ ‖G x‖^2) ℒ := by
    have H : MemLp (fun x ↦ ‖G x‖) 2 ℒ := μG.norm
    exact (memLp_two_iff_integrable_sq H.1).1 H
  let A := fun t (z : E) ↦ (∫ x, scalarDQ f t x z * ψ.val x) * inner ℝ v z
  let B := fun z : E ↦ (-(∫ x, f x * fderiv ℝ ψ.val x z)) * inner ℝ v z
  have lim : Tendsto (fun t ↦ ∫ z, A t z ∂ν) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, B z ∂ν)) := by
    let M := ‖mf.toLp f‖ * √(∫ x, ‖G x‖^2) * ‖v‖
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    · apply Eventually.of_forall
      intro t
      have mq : Measurable (fun p : E × E ↦ scalarDQ f t p.2 p.1 * ψ.val p.2) :=
        (((hf.comp (continuous_snd.add (continuous_fst.const_smul t)).measurable).sub
          (hf.comp measurable_snd)).div_const t).mul (sm.continuous.measurable.comp measurable_snd)
      exact (mq.stronglyMeasurable.integral_prod_right'.mul (continuous_const.inner continuous_id).stronglyMeasurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards [ae_restrict_mem (μ := ℒ) (sourceBall_compact d).measurableSet] with z hz
      have hz' : ‖z‖ ≤ 1 := by simpa [sourceBall, Metric.mem_closedBall] using hz
      have e : directionGrad G (-z) = fun x ↦ fderiv ℝ ψ.val x (-z) := by
        funext x
        exact gradient_inner_eq_fderiv _ _ _
      have U := directionGrad_norm_unit cG.measurable IG (z := -z) (by simpa using hz')
      have U' : ‖(localSmoothTests_fderiv_memLp Ω (-z) ψ).toLp _‖ ≤ √(∫ x, ‖G x‖^2) := by
        have T := (directionGrad_memLp cG.measurable IG (-z)).toLp_congr
          (localSmoothTests_fderiv_memLp Ω (-z) ψ) (Eventually.of_forall (congrFun e))
        rw [← T]; exact U
      have b := integral_scalarDQ_weak_bound mf ψ z ht.ne'
      change ‖(∫ x, scalarDQ f t x z * ψ.val x) * inner ℝ v z‖ ≤ M
      rw [norm_mul]
      exact mul_le_mul (b.trans (mul_le_mul_of_nonneg_left U' (norm_nonneg _)))
        ((norm_inner_le_norm (𝕜 := ℝ) v z).trans (mul_le_of_le_one_right (norm_nonneg _) hz'))
        (norm_nonneg _) (by positivity)
    · exact integrable_const _
    · exact Eventually.of_forall fun z ↦ (integral_scalarDQ_weak_tendsto mf ψ z).mul tendsto_const_nhds
  let V := ∫ x, f x • G x
  have hi : Integrable (fun x ↦ f x • G x) ℒ :=
    memLp_one_iff_integrable.mp (μG.smul mf)
  have eq (z : E) : inner ℝ V z = ∫ x, f x * fderiv ℝ ψ.val x z := by
    let L : E →L[ℝ] ℝ := innerSL ℝ z
    change inner ℝ V z = _
    rw [real_inner_comm]
    change L V = _
    rw [← L.integral_comp_comm hi]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change inner ℝ z (f x • G x) = _
    rw [real_inner_comm, real_inner_smul_left, gradient_inner_eq_fderiv]
  have he : (∫ z, B z ∂ν) = -(lmtvCd d) * (∫ x, f x * fderiv ℝ ψ.val x v) := by
    simp_rw [B, ← eq, neg_mul, integral_neg]
    rw [unitBall_direction_pairing]
  rw [he] at lim
  apply lim.congr'
  filter_upwards [movingDQ_test_eventually_eq (f := f) hΩ ψ] with t et
  have iQ := real_memLp_mul_integrable (movingDQ_memLp hΩ hf mf t)
    (ballTensorTest_memLp sm.continuous.measurable (localSmoothTests_memLp Ω ψ) v)
  rw [integral_prod _ iQ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := ℒ) (sourceBall_compact d).measurableSet] with z hz
  change A t z = _
  simp_rw [A, ballTensorTest, ← mul_assoc, et z hz, integral_mul_const]

#print axioms movingDQ_test_eventually_eq
#print axioms movingDQ_ball_distribution_limit
end
end WassersteinHarmonicMapUniqueness
