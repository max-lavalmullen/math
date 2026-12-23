import MathProofs.WassersteinMatchedPartitionCoupling
import MathProofs.WassersteinContinuityCells
import MathProofs.WassersteinCouplingGlue
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! On the manuscript's compact target, weak convergence controls the
actual squared coupling infimum, by finite null-frontier partitions.
No continuity or attainment of optimal transport is assumed. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped ENNReal Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {q : ℕ}
local notation "Y" => Coord q

theorem quadraticCost_le_of_dist_le {x y : Y} {r : ℝ} (r0 : 0 ≤ r) (h : dist x y ≤ r) :
    quadraticCost (x,y) ≤ ENNReal.ofReal ((q:ℝ)*r^2) := by
  unfold quadraticCost
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ j : Fin q, r^2 := by
      apply Finset.sum_le_sum
      intro j _
      have d := (dist_le_pi_dist x y j).trans h
      rw [Real.dist_eq] at d
      exact (sq_le_sq₀ (abs_nonneg _) r0).mpr d |>.trans_eq' (sq_abs _).symm
    _ = _ := by simp [nsmul_eq_mul]

theorem probability_pushforward_transport_of_weak_on_compact
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    {I : Type*} {F : Filter I} (α : I → ProbabilityMeasure K) (a : ProbabilityMeasure K)
    (h : Tendsto α F (𝓝 a)) :
    Tendsto (fun i ↦ wassersteinSquared ((α i : Measure K).map Subtype.val)
      ((a : Measure K).map Subtype.val)) F (𝓝 0) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := ⟨⟨neK.choose,neK.choose_spec⟩⟩
  have valM : Measurable (Subtype.val : K → Y) := measurable_subtype_coe
  obtain ⟨R,br⟩ := (Metric.isBounded_iff_subset_ball (0:Y)).mp hK.isBounded
  let L := max R 0
  have L0 : 0 ≤ L := le_max_right _ _
  let big : ℝ≥0∞ := ENNReal.ofReal ((q:ℝ)*(2*L)^2)
  let cst : K × K → ℝ≥0∞ := fun z ↦ quadraticCost (z.1.val,z.2.val)
  have bc (z : K × K) : cst z ≤ big := by
    have d₁ : dist z.1.val (0:Y) ≤ L := (show dist z.1.val (0:Y) < R from br z.1.property).le.trans (le_max_left _ _)
    have d₂ : dist z.2.val (0:Y) ≤ L := (show dist z.2.val (0:Y) < R from br z.2.property).le.trans (le_max_left _ _)
    apply quadraticCost_le_of_dist_le (by positivity : 0 ≤ 2*L)
    linarith [dist_triangle_right z.1.val z.2.val (0:Y)]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε eε
  let sm (r : ℝ) := ENNReal.ofReal ((q:ℝ)*(2*r)^2)
  have S : Tendsto sm (𝓝[Ioi 0] (0:ℝ)) (𝓝 0) := by
    have co : Continuous sm := ENNReal.continuous_ofReal.comp (by
      change Continuous (fun r : ℝ ↦ (q:ℝ)*(2*r)^2)
      fun_prop)
    have e : sm 0 = 0 := by simp [sm]
    simpa only [e] using ((co.continuousAt : ContinuousAt sm 0).continuousWithinAt (s:=Ioi 0)).tendsto
  haveI : NeBot (𝓝[Ioi 0] (0:ℝ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioi]
    exact mem_Ici.mpr le_rfl
  obtain ⟨r,rs,rp⟩ := ((S.eventually_lt_const eε).and self_mem_nhdsWithin).exists
  obtain ⟨k,C,x,cover,disj,mc,null,sub⟩ := fine_null_frontier_partition (a : Measure K) r rp
  have sc (j : Fin k) (z : K) (hz : z ∈ C j) (w : K) (hw : w ∈ C j) :
      cst (z,w) ≤ sm r := by
    have dz : dist z.val (x j).val < r := sub j hz
    have dw : dist w.val (x j).val < r := sub j hw
    apply quadraticCost_le_of_dist_le (by positivity : 0 ≤ 2*r)
    linarith [dist_triangle_right z.val w.val (x j).val]
  let W (i : I) := ∑ j, min ((α i : Measure K) (C j)) ((a : Measure K) (C j))
  have sum₁ : (∑ j, (a : Measure K) (C j)) = 1 := by
    have e : (∑ j, (a : Measure K).restrict (C j)) = (a : Measure K) := by
      rw [← Measure.sum_fintype,← Measure.restrict_iUnion disj mc,cover,Measure.restrict_univ]
    simpa only [Measure.finset_sum_apply,Measure.restrict_apply_univ,measure_univ] using
      congrArg (fun m : Measure K ↦ m univ) e
  have lw : Tendsto W F (𝓝 1) := by
    rw [← sum₁]
    apply tendsto_finset_sum
    intro j _
    have b := (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (null j)).min
      (tendsto_const_nhds (x:=(a : Measure K) (C j)) (f:=F))
    simpa only [min_self] using b
  have lr : Tendsto (fun i ↦ 1 - W i) F (𝓝 0) :=
    (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top
      (fun i ↦ (Finset.sum_le_sum (fun j _ ↦ min_le_right ..)).trans_eq sum₁)).mpr lw
  have br0 : Tendsto (fun i ↦ big*(1-W i)) F (𝓝 0) := by
    simpa only [mul_zero] using (ENNReal.Tendsto.const_mul lr (a:=big) (Or.inr ENNReal.ofReal_ne_top))
  have Ls : Tendsto (fun i ↦ sm r + big*(1-W i)) F (𝓝 (sm r)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=sm r) (f:=F)).add br0
  filter_upwards [Ls.eventually_lt_const rs] with i hi
  obtain ⟨π,h₁,h₂,c⟩ := matched_partition_coupling (α i) a C cover disj mc cst (sm r) big sc bc
  let M (z : K × K) : Y × Y := (z.1.val,z.2.val)
  have mM : Measurable M := (valM.comp measurable_fst).prodMk (valM.comp measurable_snd)
  let γ := π.map M
  have m₁ : γ.map Prod.fst = (α i : Measure K).map Subtype.val := by
    rw [Measure.map_map measurable_fst mM, show Prod.fst ∘ M = Subtype.val ∘ Prod.fst from rfl,
      ← Measure.map_map valM measurable_fst,h₁]
  have m₂ : γ.map Prod.snd = (a : Measure K).map Subtype.val := by
    rw [Measure.map_map measurable_snd mM, show Prod.snd ∘ M = Subtype.val ∘ Prod.snd from rfl,
      ← Measure.map_map valM measurable_snd,h₂]
  unfold wassersteinSquared
  refine (iInf_le _ ⟨γ,m₁,m₂⟩).trans ?_
  change (∫⁻ z, quadraticCost z ∂π.map M) ≤ ε
  rw [lintegral_map (quadraticCost_measurable q) mM]
  exact c.trans hi.le

#print axioms quadraticCost_le_of_dist_le
#print axioms probability_pushforward_transport_of_weak_on_compact
end
end WassersteinHarmonicMapUniqueness
