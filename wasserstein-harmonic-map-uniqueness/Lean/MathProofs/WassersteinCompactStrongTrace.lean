import MathProofs.WassersteinPositiveCells
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! The full strong-trace lemma on a compact metric target with finite
reference measure. Weak convergence plus convergence of power affinity
forces uniform convergence on measurable test sets. -/
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem exists_approximation_by_continuity_steps (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [ν.Regular] (hν : ν univ ≠ 0)
    {f : X → ℝ} (hf : Integrable f ν) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (k : ℕ) (C : Fin k → Set X) (v : Fin k → ℝ),
      (⋃ j, C j = univ) ∧ Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ j, MeasurableSet (C j)) ∧ (∀ j, μ (frontier (C j)) = 0) ∧
      (∀ j, 0 < ν.real (C j)) ∧ (∫ x, |f x-partitionStep C v x| ∂ν) ≤ τ := by
  let L := ν.real univ
  have hL : 0 ≤ L := measureReal_nonneg
  let ε := τ/(2*(L+1))
  have hε : 0 < ε := div_pos hτ (by linarith)
  obtain ⟨g,_,hg,hh,hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le
    (by linarith : 0 < τ/2)
  obtain ⟨r,hr,hosc⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hh) ε hε
  obtain ⟨k,C,x,hcov,hpair,hm,hn,hball⟩ := fine_null_frontier_partition μ r hr
  let v (j : Fin k) := g (x j)
  let s := partitionStep C v
  have hs := partitionStep_integrable ν C hm v
  have hpoint (y : X) : |g y-s y| ≤ ε := by
    have hy : y ∈ ⋃ j, C j := by rw [hcov]; exact mem_univ _
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    change |g y-partitionStep C v y| ≤ ε
    rw [partitionStep_apply_cell C v hpair hj]
    exact (by simpa only [Real.dist_eq,v] using hosc (hball j hj) : |g y-g (x j)| < ε).le
  have hsmall : (∫ y, |g y-s y| ∂ν) ≤ τ/2 := by
    have hgs : Integrable (fun y ↦ |g y-s y|) ν := (hgi.sub hs).abs
    have h := integral_mono hgs (integrable_const ε) hpoint
    rw [integral_const,smul_eq_mul] at h
    have hLε : L*ε ≤ τ/2 := by
      dsimp [ε]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by linarith : 0 < 2*(L+1))).mpr
      nlinarith [mul_nonneg hL hτ.le]
    exact h.trans hLε
  have hfs : Integrable (fun y ↦ |f y-g y|) ν := (hf.sub hgi).abs
  have hgs : Integrable (fun y ↦ |g y-s y|) ν := (hgi.sub hs).abs
  have happrox : (∫ y, |f y-s y| ∂ν) ≤ τ := by
    calc
      _ ≤ ∫ y, |f y-g y|+|g y-s y| ∂ν := by
        apply integral_mono (hf.sub hs).abs (hfs.add hgs)
        intro y
        exact abs_sub_le _ _ _
      _ ≤ _ := by
        rw [integral_add hfs hgs]
        simp only [Real.norm_eq_abs] at hg
        linarith
  obtain ⟨l,D,w,hDc,hDd,hDm,hDn,hDv,heq⟩ := absorb_null_cells μ ν hν C hcov hpair hm hn v
  refine ⟨l,D,w,hDc,hDd,hDm,hDn,hDv,?_⟩
  have he : (∫ y, |f y-s y| ∂ν) = ∫ y, |f y-partitionStep D w y| ∂ν :=
    integral_congr_ae (heq.mono fun y hy ↦ by change |f y-partitionStep C v y| = _; rw [hy])
  rw [← he]
  exact happrox

theorem compact_strong_trace_from_power_affinity {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure X) (μs : ℕ → ProbabilityMeasure X)
    (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular]
    (hw : Tendsto μs atTop (𝓝 μ)) (hac : (μ:Measure X) ≪ ν)
    (hent : Tendsto (fun n ↦ cellAffinityReal β (μs n : Measure X) ν univ) atTop
      (𝓝 (cellAffinityReal β (μ:Measure X) ν univ))) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ A, MeasurableSet A →
      |(μs n : Measure X).real A-(μ:Measure X).real A| < ε := by
  have hν : ν univ ≠ 0 := by
    intro hh
    have hz := hac hh
    simp at hz
  refine strong_trace_from_continuity_partitions hβ hβ' (fun n ↦ (μs n : Measure X))
    (μ:Measure X) ν (fun _ ↦ inferInstance) hac hent (fun δ hδ ↦ ?_)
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
  refine ⟨k,C,hcover,hdisj,hm,hvol,
    (fun j ↦ continuity_cells_converge_weakly μ μs hw (C j) (hn j)),?_⟩
  refine (affinity_deficit_bound_by_step_L1 hβ hβ' (μ:Measure X) ν hac C hcover hdisj hm hvol v).trans_lt ?_
  refine lt_of_le_of_lt ?_ hFτ
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg measureReal_nonneg _)
  exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _))
    (mul_le_mul_of_nonneg_left happrox (by norm_num)) hβ.le

#print axioms compact_strong_trace_from_power_affinity

end
end WassersteinHarmonicMapUniqueness
