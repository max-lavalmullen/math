import MathProofs.WassersteinDirectionalL2

/-! Actual moving cutoff in norm, followed by the fixed-direction
scalar pairing on the source domain. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

def scalarLpCut (S : Set E) (hs : MeasurableSet S) (F : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (MemLp.indicator hs (Lp.memLp F)).toLp (S.indicator F)

theorem scalarLpCut_coe {S : Set E} (hs : MeasurableSet S) (F : Lp ℝ 2 μ) :
    scalarLpCut S hs F =ᵐ[μ] S.indicator F :=
  MemLp.coeFn_toLp _

theorem scalarLpCut_sub {S : Set E} (hs : MeasurableSet S) (F G : Lp ℝ 2 μ) :
    scalarLpCut S hs (F-G) = scalarLpCut S hs F - scalarLpCut S hs G := by
  apply Lp.ext
  filter_upwards [scalarLpCut_coe hs (F-G), scalarLpCut_coe hs F, scalarLpCut_coe hs G,
    Lp.coeFn_sub F G, Lp.coeFn_sub (scalarLpCut S hs F) (scalarLpCut S hs G)] with x h hF hG hs1 hs2
  rw [h, hs2, Pi.sub_apply, hF, hG]
  by_cases hX : x ∈ S
  · simpa only [indicator_of_mem hX] using hs1
  · simp [indicator_of_notMem hX]

theorem scalarLpCut_norm_le {S : Set E} (hs : MeasurableSet S) (F : Lp ℝ 2 μ) :
    ‖scalarLpCut S hs F‖ ≤ ‖F‖ := by
  rw [scalarLpCut, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_indicator_le _)

def scalarPairDomain (Ω : Set E) (t : ℝ) (z : E) : Set E :=
  Ω ∩ (fun x ↦ x+t•z) ⁻¹' Ω

theorem scalarPairDomain_measurable {Ω : Set E} (hΩ : IsOpen Ω) (t : ℝ) (z : E) :
    MeasurableSet (scalarPairDomain Ω t z) :=
  hΩ.measurableSet.inter ((continuous_id.add continuous_const).measurable hΩ.measurableSet)

theorem scalarLpCut_moving_fixed {Ω : Set E} (hΩ : IsOpen Ω) (z : E) (G : Lp ℝ 2 μ) :
    Tendsto (fun t : ℝ ↦ scalarLpCut (scalarPairDomain Ω t z)
      (scalarPairDomain_measurable hΩ t z) G) (𝓝[≠] 0)
      (𝓝 (scalarLpCut Ω hΩ.measurableSet G)) := by
  let H := scalarLpCut Ω hΩ.measurableSet G
  let K (t : ℝ) := scalarPairDomain Ω t z
  have hm (t : ℝ) : MeasurableSet (K t) := scalarPairDomain_measurable hΩ t z
  let U (t : ℝ) := scalarLpCut (K t) (hm t) G
  let a := fun (t : ℝ) (x : E) ↦ ((K t).indicator G x - Ω.indicator G x)^2
  have ha (t : ℝ) : ∫ x, a t x ∂μ = ‖U t - H‖^2 := by
    have h := realLp_sq_norm (Lp.memLp (U t - H))
    rw [Lp.toLp_coeFn] at h
    rw [h]
    apply integral_congr_ae
    filter_upwards [scalarLpCut_coe (hm t) G, scalarLpCut_coe hΩ.measurableSet G,
      Lp.coeFn_sub (U t) H] with x h1 h2 h3
    simp only [a, h3, Pi.sub_apply]
    change U t x = (K t).indicator G x at h1
    change H x = Ω.indicator G x at h2
    rw [h1, h2]
  have hi : Integrable (fun x ↦ (G x)^2) μ :=
    (memLp_two_iff_integrable_sq (Lp.memLp G).1).1 (Lp.memLp G)
  have hl : Tendsto (fun t : ℝ ↦ ∫ x, a t x ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero E ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ (G x)^2)
    · filter_upwards with t
      exact (((Lp.memLp G).1.indicator (hm t)).sub
        ((Lp.memLp G).1.indicator hΩ.measurableSet)).aemeasurable.pow_const _ |>.aestronglyMeasurable
    · filter_upwards with t
      exact Eventually.of_forall (fun x ↦ by
        change ‖((K t).indicator G x - Ω.indicator G x)^2‖ ≤ (G x)^2
        by_cases A : x ∈ K t
        · have B : x ∈ Ω := A.1
          simp [indicator_of_mem A, indicator_of_mem B, sq_nonneg]
        · by_cases B : x ∈ Ω
          · simp [indicator_of_notMem A, indicator_of_mem B, Real.norm_of_nonneg (sq_nonneg _)]
          · simp [indicator_of_notMem A, indicator_of_notMem B, sq_nonneg])
    · exact hi
    · filter_upwards with x
      by_cases B : x ∈ Ω
      · have hc : Tendsto (fun t : ℝ ↦ x+t•z) (𝓝[≠] 0) (𝓝 x) := by
          have ch : Continuous (fun t : ℝ ↦ x+t•z) := by fun_prop
          simpa using (ch.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, x+t•z ∈ Ω := hc.eventually (hΩ.mem_nhds B)
        have he : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝[≠] 0] (fun t ↦ a t x) := by
          filter_upwards [hb] with t ht
          have k : x ∈ K t := ⟨B, ht⟩
          simp [a, indicator_of_mem k, indicator_of_mem B]
        exact tendsto_const_nhds.congr' he
      · have he : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝[≠] 0] (fun t ↦ a t x) := by
          exact Eventually.of_forall (fun t ↦ by
            have k : x ∉ K t := fun h ↦ B h.1
            simp [a, indicator_of_notMem k, indicator_of_notMem B])
        exact tendsto_const_nhds.congr' he
  rw [Metric.tendsto_nhds] at hl ⊢
  intro ε hε
  filter_upwards [hl (ε^2) (sq_pos_of_pos hε)] with t ht
  change dist (U t) H < ε
  rw [dist_eq_norm]
  rw [ha, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at ht
  nlinarith [norm_nonneg (U t - H)]

theorem scalarLpCut_moving {Ω : Set E} (hΩ : IsOpen Ω) (z : E)
    {G : ℝ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} (h : Tendsto G (𝓝[≠] 0) (𝓝 g)) :
    Tendsto (fun t : ℝ ↦ scalarLpCut (scalarPairDomain Ω t z)
      (scalarPairDomain_measurable hΩ t z) (G t)) (𝓝[≠] 0)
      (𝓝 (scalarLpCut Ω hΩ.measurableSet g)) := by
  have hg := scalarLpCut_moving_fixed hΩ z g
  rw [Metric.tendsto_nhds] at h hg ⊢
  intro ε hε
  filter_upwards [h (ε/2) (by positivity), hg (ε/2) (by positivity)] with t ha hb
  let S := scalarPairDomain Ω t z
  have hs : MeasurableSet S := scalarPairDomain_measurable hΩ t z
  calc
    _ ≤ dist (scalarLpCut S hs (G t)) (scalarLpCut S hs g) +
        dist (scalarLpCut S hs g) (scalarLpCut Ω hΩ.measurableSet g) := dist_triangle _ _ _
    _ < ε := by
      have he : dist (scalarLpCut S hs (G t)) (scalarLpCut S hs g) ≤ dist (G t) g := by
        simp only [dist_eq_norm, ← scalarLpCut_sub]
        exact scalarLpCut_norm_le hs _
      linarith

#print axioms scalarLpCut_norm_le
#print axioms scalarLpCut_moving
end
end WassersteinHarmonicMapUniqueness
