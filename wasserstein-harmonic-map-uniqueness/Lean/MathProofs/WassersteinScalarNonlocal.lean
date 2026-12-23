import MathProofs.WassersteinNonlocalScaling
import MathProofs.WassersteinScalarNormalization

/-! Bind the normalized scalar directional limit to the exact two-point
Lebesgue cross term in the published comparison argument. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem scalarDQLp_uniform_t (t : ℝ) (z : E) (F : Lp ℝ 2 ℒ) :
    ‖scalarDQLp t z F‖ ≤ |t⁻¹| * (2 * ‖F‖) := by
  rw [scalarDQLp, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hn : ‖directionalTranslate (t • z) F‖ = ‖F‖ :=
    Lp.norm_compMeasurePreserving F (measurePreserving_add_right ℒ (t • z))
  simpa only [hn, two_mul] using norm_sub_le (directionalTranslate (t • z) F) F

def lmtvScalarApprox (Ω : Set E) (t : ℝ) (f g : E → ℝ) : ℝ :=
  (∫ x in Ω, ∫ y in Ω ∩ Metric.closedBall x t, (f y-f x)*(g y-g x)) /
    (lmtvCd d * t^(d+2))

theorem lmtv_scalar_rescale {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (mf : MemLp f 2 ℒ) (mg : MemLp g 2 ℒ) {t : ℝ} (ht : 0 < t) :
    lmtvScalarApprox Ω t f g =
      (∫ z : E in sourceBall d, ∫ x : E,
        (scalarPairDomain Ω t z).indicator (fun x ↦ scalarDQ f t x z * scalarDQ g t x z) x) /
      lmtvCd d := by
  let ν := (ℒ).restrict (sourceBall d)
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  let Q := fun (z x : E) ↦ (scalarPairDomain Ω t z).indicator
    (fun x ↦ scalarDQ f t x z * scalarDQ g t x z) x
  let A := |t⁻¹| * (2 * ‖mf.toLp f‖)
  let B := |t⁻¹| * (2 * ‖mg.toLp g‖)
  have iQ : Integrable (Function.uncurry Q) (ν.prod ℒ) := by
    have hK : MeasurableSet {p : E × E | p.2 ∈ scalarPairDomain Ω t p.1} :=
      (measurable_snd hΩ.measurableSet).inter
        ((continuous_snd.add (continuous_fst.const_smul t)).measurable hΩ.measurableSet)
    have dq (a : E → ℝ) (ha : Measurable a) :
        Measurable (fun p : E × E ↦ scalarDQ a t p.2 p.1) :=
      ((ha.comp (continuous_snd.add (continuous_fst.const_smul t)).measurable).sub
        (ha.comp measurable_snd)).div_const t
    have hq : StronglyMeasurable (Function.uncurry Q) :=
      (((dq f hf).mul (dq g hg)).indicator hK).stronglyMeasurable
    apply (integrable_prod_iff hq.aestronglyMeasurable).2
    let U (z : E) := scalarLpCut (scalarPairDomain Ω t z)
      (scalarPairDomain_measurable hΩ t z) (scalarDQLp t z (mf.toLp f))
    let V (z : E) := scalarLpCut (scalarPairDomain Ω t z)
      (scalarPairDomain_measurable hΩ t z) (scalarDQLp t z (mg.toLp g))
    have he (z : E) : (fun x : E ↦ inner ℝ (U z x) (V z x)) =ᵐ[ℒ] Q z := by
      let K := scalarPairDomain Ω t z
      have hm : MeasurableSet K := scalarPairDomain_measurable hΩ t z
      filter_upwards [scalarLpCut_coe hm (scalarDQLp t z (mf.toLp f)),
        scalarLpCut_coe hm (scalarDQLp t z (mg.toLp g)), scalarDQLp_eq t z mf,
        scalarDQLp_eq t z mg] with x h1 h2 h3 h4
      change U z x = K.indicator (scalarDQLp t z (mf.toLp f)) x at h1
      change V z x = K.indicator (scalarDQLp t z (mg.toLp g)) x at h2
      rw [h1, h2, RCLike.inner_apply]
      by_cases h : x ∈ K
      · simp [Q, ← show K = scalarPairDomain Ω t z from rfl, h, h3, h4, mul_comm]
      · simp [Q, ← show K = scalarPairDomain Ω t z from rfl, h]
    refine ⟨Eventually.of_forall fun z ↦ (L2.integrable_inner (𝕜 := ℝ) (U z) (V z)).congr (he z), ?_⟩
    apply (integrable_const (μ := ν) (A^2+B^2)).mono'
    · exact hq.norm.integral_prod_right'.aestronglyMeasurable
    · exact Eventually.of_forall fun z ↦ by
        have hu : ‖U z‖ ≤ A := (scalarLpCut_norm_le _ _).trans (scalarDQLp_uniform_t t z _)
        have hv : ‖V z‖ ≤ B := (scalarLpCut_norm_le _ _).trans (scalarDQLp_uniform_t t z _)
        have H : (∫ x : E, ‖Q z x‖) ≤ ‖U z‖^2 + ‖V z‖^2 := by
          have hu' := realLp_sq_norm (Lp.memLp (U z))
          have hv' := realLp_sq_norm (Lp.memLp (V z))
          rw [Lp.toLp_coeFn] at hu' hv'
          rw [hu', hv', ← integral_add
              ((memLp_two_iff_integrable_sq (Lp.memLp (U z)).1).1 (Lp.memLp (U z)))
              ((memLp_two_iff_integrable_sq (Lp.memLp (V z)).1).1 (Lp.memLp (V z)))]
          refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) (U z) (V z)).norm.congr
            ((he z).fun_comp norm)) (((memLp_two_iff_integrable_sq (Lp.memLp (U z)).1).1
              (Lp.memLp (U z))).add ((memLp_two_iff_integrable_sq (Lp.memLp (V z)).1).1
                (Lp.memLp (V z)))) ?_
          filter_upwards [he z] with x h
          rw [← h]
          refine (norm_inner_le_norm (𝕜 := ℝ) (U z x) (V z x)).trans ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [sq_abs (U z x), sq_abs (V z x), sq_nonneg (|U z x|-|V z x|),
            abs_nonneg (U z x), abs_nonneg (V z x)]
        change ‖∫ x : E, ‖Q z x‖‖ ≤ A^2+B^2
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
        exact H.trans (by
          have hU := sq_le_sq₀ (norm_nonneg (U z)) (le_trans (norm_nonneg _) hu) |>.2 hu
          have hV := sq_le_sq₀ (norm_nonneg (V z)) (le_trans (norm_nonneg _) hv) |>.2 hv
          linarith)
  have swap : (∫ z : E, (∫ x : E, Q z x) ∂ν) = ∫ x : E, ∫ z : E, Q z x ∂ν :=
    integral_integral_swap iQ
  unfold lmtvScalarApprox
  rw [swap, pow_add]
  have hx (x : E) (h : x ∈ Ω) :
      (∫ y in Ω ∩ Metric.closedBall x t, (f y-f x)*(g y-g x)) =
        (t^d * t^2) * ∫ z : E, (fun x ↦ Q z x) x ∂ν := by
    rw [ball_shift_scale Ω hΩ.measurableSet x ht]
    have he (z : E) :
        Ω.indicator (fun _ ↦ (f (x+t•z)-f x)*(g (x+t•z)-g x)) (x+t•z) =
          t^2 * Q z x := by
      by_cases hy : x+t•z ∈ Ω
      · have hk : x ∈ scalarPairDomain Ω t z := ⟨h,hy⟩
        simp only [indicator_of_mem hy, Q, indicator_of_mem hk, scalarDQ]
        field_simp [ht.ne'] <;> ring
      · have hk : x ∉ scalarPairDomain Ω t z := fun m ↦ hy m.2
        simp [Q, indicator_of_notMem hy, indicator_of_notMem hk]
    simp_rw [he, integral_const_mul]
    ring
  have h1 : (∫ x in Ω, ∫ y in Ω ∩ Metric.closedBall x t, (f y-f x)*(g y-g x)) =
      (t^d * t^2) * (∫ x in Ω, ∫ z : E, Q z x ∂ν) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx'
    exact hx x hx'
  have h2 : (∫ x in Ω, ∫ z : E, Q z x ∂ν) = ∫ x : E, ∫ z : E, Q z x ∂ν := by
    rw [← integral_indicator hΩ.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x ↦ by
      by_cases h : x ∈ Ω
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h]
        have ht' : ∀ z, Q z x = 0 := fun z ↦
          indicator_of_notMem (fun m : x ∈ scalarPairDomain Ω t z ↦ h m.1) _
        simp [ht'])
  rw [h1, h2]
  by_cases hc : lmtvCd d = 0
  · simp [hc]
  · field_simp [hc, ht.ne', pow_ne_zero] <;> ring

theorem lmtv_scalar_nonlocal_limit (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (mf : MemLp f 2 ℒ) (mg : MemLp g 2 ℒ)
    {G H : E → E} (hG : Measurable G) (hH : Measurable H)
    (GI : Integrable (fun x ↦ ‖G x‖^2) ℒ) (HI : Integrable (fun x ↦ ‖H x‖^2) ℒ)
    (af : ∀ z ∈ sourceBall d, scalarDirectionGraph f G mf hG GI z)
    (ag : ∀ z ∈ sourceBall d, scalarDirectionGraph g H mg hH HI z) :
    Tendsto (fun t : ℝ ↦ lmtvScalarApprox Ω t f g)
      (𝓝[>] 0) (𝓝 (∫ x in Ω, inner ℝ (G x) (H x))) := by
  have h := (normalized_scalarDirectional_limit hd hΩ hf hg mf mg hG hH GI HI af ag).mono_left
    (nhdsGT_le_nhdsNE (0 : ℝ))
  apply h.congr'
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  exact (lmtv_scalar_rescale hΩ hf hg mf mg ht).symm

#print axioms lmtv_scalar_rescale
#print axioms lmtv_scalar_nonlocal_limit
end
end WassersteinHarmonicMapUniqueness
