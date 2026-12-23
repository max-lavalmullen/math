import MathProofs.WassersteinCouplingGlue
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A quadratic transport bound gives a quantitative Lévy–Prokhorov
bound. In particular zero infimum separates probability measures without
assuming existence of an optimal coupling. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric ProbabilityTheory
open scoped ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 800000

theorem quadraticCost_ge_of_dist_ge {q : ℕ} (z : Coord q × Coord q)
    {r : ℝ} (hr : 0 < r) (h : r ≤ dist z.1 z.2) :
    ENNReal.ofReal (r^2) ≤ quadraticCost z := by
  have j : ∃ j : Fin q, r ≤ dist (z.1 j) (z.2 j) := by
    by_contra! hm
    exact (not_lt_of_ge h) ((dist_pi_lt_iff hr).2 hm)
  obtain ⟨i,hi⟩ := j
  rw [Real.dist_eq] at hi
  unfold quadraticCost
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hr.le hi 2).trans ?_)
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z.1 j-z.2 j)) (Finset.mem_univ i)

theorem measure_le_thickening_plus_quadratic {q : ℕ} (a b : Measure (Coord q))
    {r : ℝ} (hr : 0 < r) {S : Set (Coord q)} (mS : MeasurableSet S) :
    a S ≤ b (thickening r S) + wassersteinSquared a b / ENNReal.ofReal (r^2) := by
  unfold wassersteinSquared
  rw [ENNReal.iInf_div_of_ne (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hr)) ENNReal.ofReal_ne_top, ENNReal.add_iInf]
  apply le_iInf
  intro π
  let Th := thickening r S
  have mT : MeasurableSet Th := isOpen_thickening.measurableSet
  have sc : Prod.fst ⁻¹' S ⊆ Prod.snd ⁻¹' Th ∪
      {z : Coord q × Coord q | ENNReal.ofReal (r^2) ≤ quadraticCost z} := by
    intro z hz
    by_cases ht : z.2 ∈ Th
    · exact Or.inl ht
    · refine Or.inr (quadraticCost_ge_of_dist_ge z hr (le_of_not_gt ?_))
      intro hd
      exact ht (mem_thickening_iff.mpr ⟨z.1,hz,by rwa [dist_comm]⟩)
  have p₁ : a S = π.val (Prod.fst ⁻¹' S) := by
    exact (congrArg (fun m : Measure (Coord q) ↦ m S) π.prop.1.symm).trans
      (Measure.map_apply measurable_fst mS)
  have p₂ : b Th = π.val (Prod.snd ⁻¹' Th) := by
    exact (congrArg (fun m : Measure (Coord q) ↦ m Th) π.prop.2.symm).trans
      (Measure.map_apply measurable_snd mT)
  have cheb := meas_ge_le_lintegral_div (μ:=π.val) (quadraticCost_measurable q).aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hr)) ENNReal.ofReal_ne_top
  rw [p₁,p₂]
  exact (measure_mono sc).trans ((measure_union_le _ _).trans (add_le_add_left cheb _))

theorem levyProkhorovEDist_le_of_quadratic {q : ℕ} (a b : Measure (Coord q))
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] {r : ℝ} (hr : 0 < r)
    (h : wassersteinSquared a b ≤ ENNReal.ofReal (r^3)) :
    levyProkhorovEDist a b ≤ ENNReal.ofReal r := by
  apply levyProkhorovEDist_le_of_forall_le
  intro ε S hε ef mS
  have eps : r ≤ ε.toReal := by
    simpa [ENNReal.toReal_ofReal hr.le] using ENNReal.toReal_mono ef.ne hε.le
  have hD : wassersteinSquared a b / ENNReal.ofReal (r^2) ≤ ENNReal.ofReal r := by
    apply (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hr))
      ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_mul hr.le,show (r*r^2) = r^3 by ring]
    exact h
  exact (measure_le_thickening_plus_quadratic a b hr mS).trans
    (add_le_add (measure_mono (thickening_mono eps S)) (hD.trans hε.le))

theorem wassersteinSquared_eq_zero_imp_eq {q : ℕ} (a b : Measure (Coord q))
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] (h : wassersteinSquared a b = 0) :
    a = b := by
  have hL : levyProkhorovEDist a b = 0 := by
    apply le_antisymm _ (zero_le _)
    apply le_of_forall_gt
    intro ε hε
    by_cases e : ε = ⊤
    · rw [e]; exact levyProkhorovEDist_lt_top a b
    have p := ENNReal.toReal_pos hε.ne' e
    have b0 := levyProkhorovEDist_le_of_quadratic a b (half_pos p) (by rw [h]; exact zero_le _)
    have st := (ENNReal.ofReal_lt_ofReal_iff p).2 (half_lt_self p)
    exact b0.trans_lt (by simpa only [ENNReal.ofReal_toReal e] using st)
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed ?_ (by simp)
  · rw [BorelSpace.measurable_eq (α:=Coord q),borel_eq_generateFrom_isClosed]
  · intro S hS
    exact measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed hL hS
      ⟨1,Real.zero_lt_one,measure_ne_top _ _⟩ ⟨1,Real.zero_lt_one,measure_ne_top _ _⟩

theorem tendsto_levyProkhorov_of_tendsto_wassersteinSquared {q : ℕ} {J : Type*} {f : Filter J}
    (a : J → Measure (Coord q)) (b : Measure (Coord q))
    [pa : ∀ j, IsProbabilityMeasure (a j)] [IsProbabilityMeasure b]
    (h : Tendsto (fun j ↦ wassersteinSquared (a j) b) f (𝓝 0)) :
    Tendsto (fun j ↦ levyProkhorovEDist (a j) b) f (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε e
  by_cases top : ε = ⊤
  · exact Eventually.of_forall fun j ↦ top.symm ▸ le_top
  have pos := ENNReal.toReal_pos e.ne' top
  let r := ε.toReal/2
  have rp : 0 < r := half_pos pos
  have lt : ENNReal.ofReal r < ε := by
    rw [← ENNReal.ofReal_toReal top]
    exact (ENNReal.ofReal_lt_ofReal_iff pos).mpr (half_lt_self pos)
  have c : 0 < ENNReal.ofReal (r^3) := ENNReal.ofReal_pos.mpr (pow_pos rp _)
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h _ c] with j hj
  exact (levyProkhorovEDist_le_of_quadratic (a j) b rp hj).trans lt.le

#print axioms tendsto_levyProkhorov_of_tendsto_wassersteinSquared
#print axioms quadraticCost_ge_of_dist_ge
#print axioms measure_le_thickening_plus_quadratic
#print axioms levyProkhorovEDist_le_of_quadratic
#print axioms wassersteinSquared_eq_zero_imp_eq
end
end WassersteinHarmonicMapUniqueness
