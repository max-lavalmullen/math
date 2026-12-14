import MathProofs.WassersteinProkhorovControl
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! Wasserstein convergence gives convergence of actual compactly
supported continuous observables. Almost-everywhere comparisons on a
positive inward strip pass to its one-sided endpoint. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric ProbabilityTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 850000

theorem wassersteinSquared_tendsto_integral_bounded {q : ℕ} {J : Type*} {l : Filter J}
    (a : J → Measure (Coord q)) (b : Measure (Coord q))
    [pa : ∀ j, IsProbabilityMeasure (a j)] [pb : IsProbabilityMeasure b]
    (h : Tendsto (fun j ↦ wassersteinSquared (a j) b) l (𝓝 0))
    (f : BoundedContinuousFunction (Coord q) ℝ) :
    Tendsto (fun j ↦ ∫ y, f y ∂a j) l (𝓝 (∫ y, f y ∂b)) := by
  let F (j : J) : ProbabilityMeasure (Coord q) := ⟨a j,pa j⟩
  let B : ProbabilityMeasure (Coord q) := ⟨b,pb⟩
  let E := homeomorph_probabilityMeasure_levyProkhorov (Ω := Coord q)
  have hP := tendsto_levyProkhorov_of_tendsto_wassersteinSquared a b h
  have hR := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hP
  have hd : Tendsto (fun j ↦ dist (E (F j)) (E B)) l (𝓝 0) := by
    change Tendsto (fun j ↦ levyProkhorovDist (a j) b) l (𝓝 0)
    simpa only [Function.comp_apply,levyProkhorovDist,ENNReal.toReal_zero] using hR
  have he : Tendsto (E ∘ F) l (𝓝 (E B)) := tendsto_iff_dist_tendsto_zero.mpr hd
  have hw : Tendsto F l (𝓝 B) := by
    have S := E.symm.continuous.continuousAt.tendsto.comp he
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using S
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f

theorem wassersteinSquared_tendsto_integral_compact {q : ℕ} {J : Type*} {l : Filter J}
    (a : J → Measure (Coord q)) (b : Measure (Coord q))
    [pa : ∀ j, IsProbabilityMeasure (a j)] [pb : IsProbabilityMeasure b]
    (h : Tendsto (fun j ↦ wassersteinSquared (a j) b) l (𝓝 0))
    {f : Coord q → ℝ} (fc : Continuous f) (fs : HasCompactSupport f) :
    Tendsto (fun j ↦ ∫ y, f y ∂a j) l (𝓝 (∫ y, f y ∂b)) := by
  obtain ⟨M,hM⟩ := fc.bounded_above_of_compact_support fs
  let g : BoundedContinuousFunction (Coord q) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f,fc⟩ (M+M) (by
      intro x y
      change dist (f x) (f y) ≤ _
      exact (dist_le_norm_add_norm _ _).trans (add_le_add (hM x) (hM y)))
  exact wassersteinSquared_tendsto_integral_bounded a b h g

theorem inward_interval_filter_ae_intersects {s : ℝ} (hs : 0 < s) {P Q : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝[Ioc 0 s] (0:ℝ), P t)
    (hQ : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), Q t) :
    ∃ t, P t ∧ Q t := by
  obtain ⟨r,rp,hin⟩ := Metric.mem_nhdsWithin_iff.mp hP
  let d := min (r/2) s
  have dp : 0 < d := lt_min (half_pos rp) hs
  have H : Ioc 0 d ⊆ Ioc 0 s := fun t ht ↦ ⟨ht.1,ht.2.trans (min_le_right ..)⟩
  have hx : (volume : Measure ℝ).restrict (Ioc 0 d) ≠ 0 := by
    rw [ne_eq,Measure.restrict_eq_zero,Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.mpr dp
  haveI : NeBot (ae ((volume : Measure ℝ).restrict (Ioc 0 d))) := ae_neBot.mpr hx
  refine ((ae_restrict_of_ae_restrict_of_subset H hQ).and
    (ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc)).exists.imp ?_
  rintro t ⟨hq,ht⟩
  have tb : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact (ht.2.trans (min_le_left ..)).trans_lt (half_lt_self rp)
  exact ⟨hin ⟨tb,H ht⟩,hq⟩

theorem scalar_inward_limits_eq_of_ae {s : ℝ} (hs : 0 < s)
    {a b : ℝ → ℝ} {x y : ℝ}
    (ha : Tendsto a (𝓝[Ioc 0 s] 0) (𝓝 x)) (hb : Tendsto b (𝓝[Ioc 0 s] 0) (𝓝 y))
    (eq : a =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] b) : x = y := by
  by_contra h
  have nb : ({0} : Set ℝ)ᶜ ∈ 𝓝 (x-y) :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa using sub_ne_zero.mpr h)
  obtain ⟨t,ht,et⟩ := inward_interval_filter_ae_intersects hs ((ha.sub hb).eventually nb) eq
  exact ht (by simpa using sub_eq_zero.mpr et)

theorem inward_wasserstein_endpoint_supported {q : ℕ} {s : ℝ} (hs : 0 < s)
    {K : Set (Coord q)} (hK : IsClosed K)
    {F : ℝ → Measure (Coord q)} {a : Measure (Coord q)}
    [pF : ∀ t, IsProbabilityMeasure (F t)] [pa : IsProbabilityMeasure a]
    (sub : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), F t Kᶜ = 0)
    (lim : Tendsto (fun t ↦ wassersteinSquared (F t) a) (𝓝[Ioc 0 s] 0) (𝓝 0)) :
    a Kᶜ = 0 := by
  obtain ⟨t,_,ht⟩ := inward_interval_filter_ae_intersects hs
    (P:=fun _ ↦ True) (Eventually.of_forall (fun _ ↦ trivial)) sub
  have ne : K.Nonempty := by
    by_contra hn
    have he : K = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [he,compl_empty,measure_univ] at ht
    exact one_ne_zero ht
  let f (y : Coord q) : ℝ := min (infDist y K) 1
  have ff : Continuous f := (continuous_infDist_pt K : Continuous (fun y : Coord q ↦ infDist y K)).min continuous_const
  have fn (y : Coord q) : 0 ≤ f y := le_min infDist_nonneg zero_le_one
  have fp (y : Coord q) : f y ≤ 1 := min_le_right _ _
  let g : BoundedContinuousFunction (Coord q) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f,ff⟩ 2 (by
      intro x y
      change dist (f x) (f y) ≤ 2
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [fn x,fp y],by linarith [fp x,fn y]⟩)
  have J : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s), (∫ y, f y ∂F t) = 0 := by
    filter_upwards [sub] with t st
    exact integral_eq_zero_of_ae ((ae_iff.mpr st : ∀ᵐ y ∂F t, y ∈ K).mono fun y hy ↦
      by
        change f y = (0:ℝ)
        simp only [f,infDist_zero_of_mem hy,min_eq_left zero_le_one])
  have L := wassersteinSquared_tendsto_integral_bounded F a lim g
  have eq : (∫ y, f y ∂a) = 0 :=
    scalar_inward_limits_eq_of_ae hs L tendsto_const_nhds J
  have int : Integrable f a := Integrable.of_bound ff.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_of_nonneg (fn x)] using fp x)
  have ae := (integral_eq_zero_iff_of_nonneg (fun x ↦ fn x) int).mp eq
  apply ae_iff.mp
  filter_upwards [ae] with x hx
  by_contra nx
  exact (lt_min ((hK.notMem_iff_infDist_pos ne).mp nx) zero_lt_one).ne' hx

#print axioms wassersteinSquared_tendsto_integral_bounded
#print axioms wassersteinSquared_tendsto_integral_compact
#print axioms inward_wasserstein_endpoint_supported
#print axioms inward_interval_filter_ae_intersects
#print axioms scalar_inward_limits_eq_of_ae
end
end WassersteinHarmonicMapUniqueness
