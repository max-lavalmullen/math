import MathProofs.WassersteinPartitionTV
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform high-average bounds for arbitrary finite partitions of an
absolutely continuous measure. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X J : Type*} [MeasurableSpace X] [Fintype J]

def realDensity (μ ν : Measure X) (x : X) : ℝ := (μ.rnDeriv ν x).toReal

theorem high_density_set_bound (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hac : μ ≪ ν) (M : ℝ) (hM : 0 ≤ M) {B : Set X} (hB : MeasurableSet B)
    (havg : M*ν.real B ≤ μ.real B) :
    μ.real B ≤ 2*(∫ x in {x | M/2 < realDensity μ ν x}, realDensity μ ν x ∂ν) := by
  let r := realDensity μ ν
  let T := {x | M/2 < r x}
  have hr : Integrable r ν := integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv
    (μ := μ) (ν := ν) (s := univ) (measure_ne_top _ _))
  have hm : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hT : MeasurableSet T := measurableSet_lt measurable_const hm
  have hrn (x : X) : 0 ≤ r x := ENNReal.toReal_nonneg
  have hbound : ∫ x in B, r x ∂ν ≤ ∫ x in B, M/2 + T.indicator r x ∂ν := by
    apply integral_mono hr.integrableOn
      ((integrable_const (M/2)).add ((hr.indicator hT).integrableOn))
    intro x
    change r x ≤ M/2 + T.indicator r x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      linarith
    · rw [indicator_of_notMem hx,add_zero]
      exact le_of_not_gt hx
  have hTbound : (∫ x in B, T.indicator r x ∂ν) ≤ ∫ x in T, r x ∂ν := by
    rw [← integral_indicator hB,← integral_indicator hT]
    apply integral_mono ((hr.indicator hT).indicator hB) (hr.indicator hT)
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun x _ ↦ hrn x) _
  have hsplit : μ.real B ≤ (M/2)*ν.real B + ∫ x in T, r x ∂ν := by
    rw [← Measure.setIntegral_toReal_rnDeriv' hac hB]
    apply hbound.trans
    rw [integral_add (integrable_const _) ((hr.indicator hT).integrableOn),
      setIntegral_const,smul_eq_mul,mul_comm (ν.real B)]
    exact add_le_add_left hTbound _
  linarith

theorem highCellMass_uniform_tail (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hac : μ ≪ ν) (C : J → Set X)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hMeas : ∀ j, MeasurableSet (C j)) (M : ℝ) (hM : 0 ≤ M) :
    highCellMass μ ν C M ≤ 2*(∫ x in {x | M/2 < realDensity μ ν x}, realDensity μ ν x ∂ν) := by
  classical
  let bad : Finset J := Finset.univ.filter (fun j ↦ ¬ μ.real (C j) ≤ M*ν.real (C j))
  let B := ⋃ j ∈ bad, C j
  have hd : PairwiseDisjoint (↑bad : Set J) C := fun _ _ _ _ h ↦ hdisj h
  have hMB : MeasurableSet B := MeasurableSet.biUnion bad.countable_toSet fun j _ ↦ hMeas j
  have hsum (σ : Measure X) [IsFiniteMeasure σ] :
      σ.real B = ∑ j ∈ bad, σ.real (C j) :=
    measureReal_biUnion_finset hd (fun j _ ↦ hMeas j)
  have havg : M*ν.real B ≤ μ.real B := by
    rw [hsum ν,hsum μ,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact (lt_of_not_ge (Finset.mem_filter.mp hj).2).le
  have hh : highCellMass μ ν C M = μ.real B := by
    rw [hsum μ, highCellMass]
    simp only [bad, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : μ.real (C j) ≤ M*ν.real (C j) <;> simp [h]
  rw [hh]
  exact high_density_set_bound μ ν hac M hM hMB havg


theorem density_tails_tendsto_zero (μ ν : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ ↦ ∫ x in {x | (n:ℝ)/2 < realDensity μ ν x},
      realDensity μ ν x ∂ν) atTop (𝓝 0) := by
  let r := realDensity μ ν
  let T (n : ℕ) := {x | (n:ℝ)/2 < r x}
  have hmeas : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hm (n : ℕ) : MeasurableSet (T n) := measurableSet_lt measurable_const hmeas
  have hi : Integrable r ν := integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (μ:=μ) (ν:=ν) (s:=univ) (measure_ne_top _ _))
  have hh := tendsto_integral_of_dominated_convergence (μ:=ν)
    (F := fun n ↦ (T n).indicator r) (f := fun _ ↦ (0:ℝ)) r
    (fun n ↦ (hmeas.indicator (hm n)).aestronglyMeasurable) hi
    (fun n ↦ ae_of_all _ fun x ↦ by
      have hz : 0 ≤ r x := ENNReal.toReal_nonneg
      by_cases hx : x ∈ T n <;> simp [indicator_of_mem, indicator_of_notMem,hx,hz,abs_of_nonneg])
    (ae_of_all _ fun x ↦ by
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_gt (2*r x)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
      have hnot : x ∉ T n := by change ¬ ((n:ℝ)/2 < r x); linarith
      exact (indicator_of_notMem hnot _).symm)
  simpa only [integral_zero, integral_indicator (hm _)] using hh

#print axioms density_tails_tendsto_zero

#print axioms highCellMass_uniform_tail

end
end WassersteinHarmonicMapUniqueness
