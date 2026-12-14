import MathProofs.WassersteinDirectionalL2

/-! Translation continuity and Jensen applied to the actual averaged error,
not just a pointwise or weak derivative limit. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [SigmaFinite μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [μ.IsAddRightInvariant]

theorem scalarDQLp_smooth_strong
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (mf : MemLp f 2 μ) (z : E)
    (mg : MemLp (fun x ↦ fderiv ℝ f x z) 2 μ) :
    Tendsto (fun t : ℝ ↦ scalarDQLp t z (mf.toLp f)) (𝓝[≠] 0) (𝓝 (mg.toLp _)) := by
  let g : E → ℝ := fun x ↦ fderiv ℝ f x z
  let G := mg.toLp g
  have cg : Continuous g := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := directionalTranslate_sub_tendsto G z
  rw [Metric.tendsto_nhds] at hh
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (hh (ε/2) (by positivity))
  have ht0 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have htδ : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < δ :=
    mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hδ)
      (fun _ hh ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hh))
  filter_upwards [ht0, htδ] with t ht htd
  let η : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure η := ⟨by simp [η, Real.volume_Icc]⟩
  let A := fun p : ℝ × E ↦ (g (p.2 + (p.1*t) • z) - g p.2)^2
  have hca : Continuous A :=
    ((cg.comp (by fun_prop : Continuous fun p : ℝ × E ↦ p.2 + (p.1*t) • z)).sub
      (cg.comp continuous_snd)).pow 2
  have nonneg (p : ℝ × E) : 0 ≤ A p := sq_nonneg _
  have ha (u : ℝ) : Integrable (fun x : E ↦ A (u,x)) μ ∧
      (∫ x : E, A (u,x) ∂μ) = ‖directionalTranslate ((u*t) • z) G - G‖^2 := by
    have hpr := measurePreserving_add_right μ ((u*t) • z)
    have he := (mg.coeFn_toLp).comp_tendsto hpr.quasiMeasurePreserving.tendsto_ae
    have eq : (fun x : E ↦ (G (x + (u*t) • z) - G x)^2) =ᵐ[μ] (fun x ↦ A (u,x)) := by
      filter_upwards [mg.coeFn_toLp, he] with x h h'
      change G x = g x at h
      change G (x + (u*t) • z) = g (x + (u*t) • z) at h'
      simp only [A, h, h']
    have h := realLp_integral_translation_sq G ((u*t) • z)
    exact ⟨h.1.congr eq, (integral_congr_ae eq.symm).trans h.2⟩
  have hb : ∀ᵐ u ∂η, (∫ x : E, A (u,x) ∂μ) ≤ (ε/2)^2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))] with u hu
    have q : |u*t| < δ := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hu.2).trans_lt htd
    have k : ‖directionalTranslate ((u*t) • z) G - G‖ < ε/2 :=
      by simpa [dist_zero_right, Real.dist_eq] using hd (y := u*t) (by simpa only [Real.dist_eq, sub_zero] using q)
    rw [(ha u).2]
    nlinarith [norm_nonneg (directionalTranslate ((u*t) • z) G - G)]
  have hnorm (u : ℝ) : (∫ x : E, ‖A (u,x)‖ ∂μ) = ∫ x : E, A (u,x) ∂μ := by
    simp only [Real.norm_of_nonneg (nonneg _)]
  have hip : Integrable A (η.prod μ) := by
    apply (integrable_prod_iff hca.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun u ↦ (ha u).1, ?_⟩
    apply (integrable_const (μ := η) ((ε/2)^2)).mono'
    · exact hca.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [hb] with u hu
      change ‖∫ x : E, ‖A (u,x)‖ ∂μ‖ ≤ (ε/2)^2
      rw [hnorm, Real.norm_of_nonneg (integral_nonneg fun x ↦ nonneg (u,x))]
      exact hu
  have his : Integrable (fun x : E ↦ ∫ u : ℝ, A (u,x) ∂η) μ :=
    hip.swap.integral_prod_left
  have hJ (x : E) : (scalarDQ f t x z - g x)^2 ≤ ∫ u : ℝ, A (u,x) ∂η := by
    let H : ℝ → ℝ := fun u ↦ g (x + (u*t) • z) - g x
    have cH : Continuous H := (cg.comp (by fun_prop : Continuous fun u : ℝ ↦ x + (u*t) • z)).sub continuous_const
    have hH : (∫ u, H u ∂η) = scalarDQ f t x z - g x := by
      rw [scalarDQ_average hf x z ht]
      change (∫ u : ℝ, g (x+(u*t)•z) - g x ∂η) = (∫ u, g (x+(u*t)•z) ∂η) - g x
      have ii : Integrable (fun u : ℝ ↦ g (x+(u*t)•z)) η :=
        (show Continuous (fun u : ℝ ↦ g (x+(u*t)•z)) from cg.comp (by fun_prop)).integrableOn_Icc
      rw [integral_sub ii (integrable_const _)]
      simp
    rw [← hH]
    exact convexOn_real_sq_univ.map_integral_le (by fun_prop) isClosed_univ
      (Eventually.of_forall (fun _ ↦ mem_univ _)) cH.integrableOn_Icc (cH.pow 2).integrableOn_Icc
  let F := scalarDQLp t z (mf.toLp f) - G
  have qE : F =ᵐ[μ] fun x ↦ scalarDQ f t x z - g x := by
    filter_upwards [Lp.coeFn_sub (scalarDQLp t z (mf.toLp f)) G,
      scalarDQLp_eq t z mf, mg.coeFn_toLp] with x hs hq hg
    change G x = g x at hg
    simpa only [F, Pi.sub_apply, hq, hg] using hs
  have hF := realLp_sq_norm (Lp.memLp F)
  rw [Lp.toLp_coeFn] at hF
  have hiF := (memLp_two_iff_integrable_sq (Lp.memLp F).1).1 (Lp.memLp F)
  have hhF : ‖F‖^2 ≤ (ε/2)^2 := by
    rw [hF]
    have hEq : (fun x ↦ (F x)^2) =ᵐ[μ] (fun x ↦ (scalarDQ f t x z - g x)^2) :=
      qE.fun_comp (fun r : ℝ ↦ r^2)
    rw [integral_congr_ae hEq]
    calc
      _ ≤ ∫ x : E, (∫ u : ℝ, A (u,x) ∂η) ∂μ :=
        integral_mono (hiF.congr hEq) his hJ
      _ = ∫ u : ℝ, (∫ x : E, A (u,x) ∂μ) ∂η := integral_integral_swap hip.swap
      _ ≤ (ε/2)^2 := by
        simpa using integral_mono_ae hip.integral_prod_left (integrable_const ((ε/2)^2)) hb
  rw [dist_eq_norm]
  change ‖F‖ < ε
  nlinarith [norm_nonneg F]

#print axioms scalarDQLp_smooth_strong
end
end WassersteinHarmonicMapUniqueness
