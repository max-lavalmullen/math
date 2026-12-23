import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Nested nonempty closed convex sublevels with uniformly bounded
witnesses meet in a Hilbert space. The proof uses only norm projections
and strong limits, not weak compactness. -/
open Set Filter InnerProductSpace
open scoped Topology

namespace MathProofs.SequentialRobustLearning

theorem hilbert_nested_closed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : ℕ → Set H}
    (hC : Antitone C) (hclosed : ∀ n, IsClosed (C n))
    (hconv : ∀ n, Convex ℝ (C n)) {R : ℝ}
    (hbounded : ∀ n, ∃ x ∈ C n, ‖x‖ ≤ R) :
    ∃ x, ∀ n, x ∈ C n := by
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨x,hx,_⟩ := hbounded n
    exact ⟨x,hx⟩
  have hP (n : ℕ) := exists_norm_eq_iInf_of_complete_convex (hn n)
    (hclosed n).isComplete (hconv n) (0 : H)
  choose x hx hmin using hP
  have hmin' (n : ℕ) (y : H) (hy : y ∈ C n) : ‖x n‖ ≤ ‖y‖ := by
    simpa using (hmin n).le.trans
      (ciInf_le ⟨0,by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩ (⟨y,hy⟩ : C n))
  have hR : 0 ≤ R := by
    obtain ⟨y,_,hy⟩ := hbounded 0
    exact (norm_nonneg y).trans hy
  have hxR (n : ℕ) : ‖x n‖ ≤ R := by
    obtain ⟨y,hy,hyr⟩ := hbounded n
    exact (hmin' n y hy).trans hyr
  let p (n : ℕ) := ‖x n‖^2
  have hp : Monotone p := fun n m hnm ↦ pow_le_pow_left₀ (norm_nonneg _)
    (hmin' n (x m) (hC hnm (hx m))) _
  have hpB : BddAbove (range p) := by
    refine ⟨R^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hxR n) _
  have hpL := tendsto_atTop_ciSup hp hpB
  have hdist (n m : ℕ) (hnm : n ≤ m) : dist (x n) (x m)^2 ≤ 2*(p m-p n) := by
    have hm : midpoint ℝ (x n) (x m) ∈ C n :=
      (hconv n).midpoint_mem (hx n) (hC hnm (hx m))
    have hl := pow_le_pow_left₀ (norm_nonneg _) (hmin' n _ hm) 2
    have hn₂ : ‖midpoint ℝ (x n) (x m)‖ = ‖x n+x m‖/2 := by
      rw [midpoint_eq_smul_add, norm_smul, Real.norm_eq_abs, invOf_eq_inv, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
      ring
    rw [hn₂] at hl
    have hpar := parallelogram_law_with_norm ℝ (x n) (x m)
    rw [dist_eq_norm]
    dsimp [p]
    nlinarith only [hpar,hl]
  have hCA : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < ε^2/4 := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hpL _ hε2)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hd' (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (hij : i ≤ j) :
        dist (x i) (x j) < ε := by
      have H := hdist i j hij
      have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hN i hi : |p i - ⨆ n, p n| < ε^2/4)
      have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hN j hj : |p j - ⨆ n, p n| < ε^2/4)
      by_contra! h
      have H2 := pow_le_pow_left₀ hε.le h 2
      linarith
    rcases le_total n m with hnm|hmn
    · exact hd' n m hn hm hnm
    · rw [dist_comm]
      exact hd' m n hm hn hmn
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hCA
  exact ⟨y,fun n ↦ (hclosed n).mem_of_tendsto hy
    (eventually_atTop.2 ⟨n,fun m hm ↦ hC hm (hx m)⟩)⟩

#print axioms hilbert_nested_closed_convex

end MathProofs.SequentialRobustLearning
