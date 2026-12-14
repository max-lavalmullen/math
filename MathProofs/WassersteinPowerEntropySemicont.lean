import MathProofs.WassersteinEuclideanStrongTrace

/-! Lower semicontinuity of the actual confined power entropy at an
absolutely continuous limit, proved by finite continuity partitions. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem compact_powerAffinity_eventually_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure X) (μs : ℕ → ProbabilityMeasure X)
    (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular]
    (hw : Tendsto μs atTop (𝓝 μ)) (hac : (μ:Measure X) ≪ ν)
    (b : ℝ) (hb : cellAffinityReal β (μ : Measure X) ν univ < b) :
    ∀ᶠ n in atTop, cellAffinityReal β (μs n : Measure X) ν univ < b := by
  have hν : ν univ ≠ 0 := by
    intro hh
    have hz := hac hh
    simp at hz
  let δ := (b - cellAffinityReal β (μ : Measure X) ν univ)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let f := realDensity (μ : Measure X) ν
  have hf : Integrable f ν := integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (μ := (μ:Measure X)) (ν := ν) (s := univ) (measure_ne_top _ _))
  let F (b : ℝ) := (2*b)^β*(ν.real univ)^(1-β)
  have hF : Continuous F := (((Real.continuous_rpow_const hβ.le).comp
    (continuous_const.mul continuous_id))).mul continuous_const
  have hF0 : F 0 = 0 := by simp [F,Real.zero_rpow hβ.ne']
  have hpre := Metric.continuousAt_iff.mp (hF.continuousAt (x := (0:ℝ))) δ hδ
  obtain ⟨r,hr,hrF⟩ := hpre
  let τ := r/2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτr : dist τ 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hτ]
    dsimp [τ]
    linarith
  have hFτ : F τ < δ := by
    have hh := hrF hτr
    rw [hF0,Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  obtain ⟨k,C,v,hcover,hdisj,hm,hn,hvol,happrox⟩ :=
    exists_approximation_by_continuity_steps (μ:Measure X) ν hν hf hτ
  have hsmall : (∑ j, cellDeficit β (μ : Measure X) ν (C j)) < δ := by
    refine (affinity_deficit_bound_by_step_L1 hβ hβ' (μ:Measure X) ν hac C hcover hdisj hm hvol v).trans_lt ?_
    refine lt_of_le_of_lt ?_ hFτ
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg measureReal_nonneg _)
    exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _))
      (mul_le_mul_of_nonneg_left happrox (by norm_num)) hβ.le
  have hW (σ : Measure X) [IsFiniteMeasure σ] :
      (∑ j, cellWeight β σ ν (C j)) =
      cellAffinityReal β σ ν univ + (∑ j, cellDeficit β σ ν (C j)) := by
    unfold cellDeficit
    rw [Finset.sum_sub_distrib, ← cellAffinityReal_partition hβ hβ' σ ν C hcover hdisj hm]
    ring
  have hsum : Tendsto (fun n ↦ ∑ j, cellWeight β (μs n : Measure X) ν (C j)) atTop
      (𝓝 (∑ j, cellWeight β (μ : Measure X) ν (C j))) := by
    refine tendsto_finset_sum _ (fun j _ ↦ ?_)
    exact (((Real.continuous_rpow_const hβ.le).tendsto _).comp
      (continuity_cells_converge_weakly μ μs hw (C j) (hn j))).mul_const _
  have hh : (∑ j, cellWeight β (μ : Measure X) ν (C j)) < b := by
    rw [hW]
    dsimp [δ] at hsmall
    linarith
  filter_upwards [hsum.eventually_lt_const hh] with n hN
  rw [hW] at hN
  have hnn : 0 ≤ ∑ j, cellDeficit β (μs n : Measure X) ν (C j) :=
    Finset.sum_nonneg fun j _ ↦ cellDeficit_nonneg hβ hβ' _ _ _
  linarith

theorem euclidean_powerEntropy_eventually_gt {q : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure (Coord q)) (μs : ℕ → ProbabilityMeasure (Coord q))
    {C : Set (Coord q)} (hc : IsCompact C)
    (hμ : (μ:Measure (Coord q)) Cᶜ = 0)
    (hμs : ∀ n, (μs n : Measure (Coord q)) Cᶜ = 0)
    (hac : (μ:Measure (Coord q)) ≪ volume)
    (hw : Tendsto μs atTop (𝓝 μ))
    (l : ℝ) (hl : l < powerEntropy β (μ : Measure (Coord q))) :
    ∀ᶠ n in atTop, l < powerEntropy β (μs n : Measure (Coord q)) := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let f : C → Coord q := Subtype.val
  have hC := hc.isClosed.measurableSet
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hC
  have hR : range f = C := Subtype.range_coe
  let ν : Measure C := (volume : Measure (Coord q)).comap f
  haveI : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure (Coord q)).comap f) univ < ⊤
    rw [hf.comap_apply,image_univ,hR]
    exact hc.measure_lt_top⟩
  have hν : ν.map f = (volume : Measure (Coord q)).restrict C := by
    rw [show ν = _ from rfl,hf.map_comap,hR]
  let lift (m : ProbabilityMeasure (Coord q)) (hm : (m:Measure (Coord q)) Cᶜ = 0) :
      ProbabilityMeasure C :=
    ⟨(m:Measure (Coord q)).comap f, hf.isProbabilityMeasure_comap (by
      rw [hR]; exact hm)⟩
  let m := lift μ hμ
  let ms (n : ℕ) := lift (μs n) (hμs n)
  have hmap (m : ProbabilityMeasure (Coord q)) (hm : (m:Measure (Coord q)) Cᶜ = 0) :
      ((lift m hm : ProbabilityMeasure C) : Measure C).map f = m := by
    change ((m:Measure (Coord q)).comap f).map f = m
    rw [hf.map_comap,hR,Measure.restrict_eq_self_of_ae_mem hm]
  have hmac : (m:Measure C) ≪ ν := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hz
    change ((μ:Measure (Coord q)).comap f) A = 0
    change ((volume : Measure (Coord q)).comap f) A = 0 at hz
    rw [hf.comap_apply] at hz ⊢
    exact hac hz
  have hweak : Tendsto ms atTop (𝓝 m) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro G
    obtain ⟨H,_,hHG⟩ :=
      G.exists_extension_norm_eq_of_isClosedEmbedding hc.isClosed.isClosedEmbedding_subtypeVal
    have hI (m' : ProbabilityMeasure (Coord q)) (hm' : (m':Measure (Coord q)) Cᶜ = 0) :
        (∫ x, G x ∂((lift m' hm' : ProbabilityMeasure C) : Measure C)) =
        ∫ x, H x ∂(m':Measure (Coord q)) := by
      rw [← hmap m' hm', hf.integral_map]
      exact congrArg (fun u : C → ℝ ↦ ∫ x, u x ∂((lift m' hm' : ProbabilityMeasure C) : Measure C)) hHG.symm
    have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw H
    simpa only [m,ms,hI] using hT
  have hV (m' : ProbabilityMeasure (Coord q)) (hm' : (m':Measure (Coord q)) Cᶜ = 0) :
      cellAffinityReal β ((lift m' hm' : ProbabilityMeasure C) : Measure C) ν univ =
        -powerEntropy β (m':Measure (Coord q)) := by
    rw [← cellAffinity_map_embedding hf, hmap m' hm',hν,
      negative_powerEntropy_on_compact_reference hβ hβ' _ hc hm']
  have hh : cellAffinityReal β (m:Measure C) ν univ < -l := by
    rw [hV μ hμ]
    linarith
  filter_upwards [compact_powerAffinity_eventually_lt hβ hβ' m ms ν hweak hmac (-l) hh]
    with n hn
  change cellAffinityReal β ((lift (μs n) (hμs n) : ProbabilityMeasure C) : Measure C) ν univ < -l at hn
  rw [hV (μs n) (hμs n)] at hn
  linarith

/-- Lower semicontinuity plus an eventual upper comparison suffices to apply
the strong-trace theorem. This isolates the harmonic comparison input. -/
theorem euclidean_powerEntropy_tendsto_of_upper {q : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure (Coord q)) (μs : ℕ → ProbabilityMeasure (Coord q))
    {C : Set (Coord q)} (hc : IsCompact C)
    (hμ : (μ:Measure (Coord q)) Cᶜ = 0)
    (hμs : ∀ n, (μs n : Measure (Coord q)) Cᶜ = 0)
    (hac : (μ:Measure (Coord q)) ≪ volume)
    (hw : Tendsto μs atTop (𝓝 μ))
    (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 (powerEntropy β (μ : Measure (Coord q)))))
    (hupper : ∀ᶠ n in atTop, powerEntropy β (μs n : Measure (Coord q)) ≤ u n) :
    Tendsto (fun n ↦ powerEntropy β (μs n : Measure (Coord q))) atTop
      (𝓝 (powerEntropy β (μ : Measure (Coord q)))) := by
  rw [tendsto_order]
  refine ⟨euclidean_powerEntropy_eventually_gt hβ hβ' μ μs hc hμ hμs hac hw, ?_⟩
  intro r hr
  filter_upwards [hupper, hu.eventually_lt_const hr] with n he hn
  exact he.trans_lt hn

#print axioms euclidean_powerEntropy_eventually_gt
#print axioms euclidean_powerEntropy_tendsto_of_upper
end
end WassersteinHarmonicMapUniqueness
