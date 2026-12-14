import MathProofs.SequentialFiniteSaddle
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Compactness and attainment for finite moment hulls, including zero-mass coordinates. -/

open scoped BigOperators Topology
open Set
noncomputable section
namespace MathProofs.SequentialFiniteSaddle

theorem convexHull_compact_moments {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (s : Set E) (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let n := Module.finrank ℝ E + 2
  let B (k : Fin n) := stdSimplex ℝ (Fin k.val) ×ˢ
    Set.pi Set.univ (fun _ : Fin k.val ↦ s)
  let F (k : Fin n) (z : (Fin k.val → ℝ) × (Fin k.val → E)) :=
    ∑ i, z.1 i • z.2 i
  have hb (k : Fin n) : IsCompact (B k) :=
    (isCompact_stdSimplex _).prod (isCompact_univ_pi fun _ ↦ hs)
  have hf (k : Fin n) : Continuous (F k) := by
    unfold F
    fun_prop
  suffices h : convexHull ℝ s = ⋃ k : Fin n, F k '' B k by
    rw [h]
    exact isCompact_iUnion fun k ↦ (hb k).image (hf k)
  ext x
  constructor
  · intro hx
    obtain ⟨J, inst, z, w, hz, ha, hp, hw, hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
    letI := inst
    have hc : Fintype.card J ≤ Module.finrank ℝ E + 1 :=
      ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let k : Fin n := ⟨Fintype.card J, by dsimp [n]; omega⟩
    let e : J ≃ Fin k.val := Fintype.equivFin J
    rw [mem_iUnion]
    refine ⟨k, ⟨w ∘ e.symm, z ∘ e.symm⟩, ?_, ?_⟩
    · refine ⟨⟨fun i ↦ (hp (e.symm i)).le, ?_⟩, ?_⟩
      · exact (e.symm.sum_comp w).trans hw
      · intro i _
        exact hz ⟨e.symm i, rfl⟩
    · exact (e.symm.sum_comp (fun i ↦ w i • z i)).trans hx'
  · intro hx
    obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.mp hx
    unfold F
    exact (convex_convexHull ℝ s).sum_mem
      (fun i _ ↦ hy.1.1 i) hy.1.2
      (fun i _ ↦ subset_convexHull ℝ s (hy.2 i (mem_univ i)))

variable {ι : Type*} [Fintype ι]

theorem risk_eq_value_add_of_bounded (P : Moments ι) (d : ι → ℝ)
    (hb : ∀ i, |first P i| ≤ mass P i / 2) :
    risk P d = value P + ∑ i, (first P i - mass P i * d i)^2 / mass P i := by
  rw [value, risk, risk, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hm : mass P i = 0
  · have hu : first P i = 0 := by
      have hi := hb i
      rw [hm, zero_div] at hi
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    simp [hm, hu]
  · unfold report
    field_simp [hm]
    ring

theorem value_formula (P : Moments ι) :
    value P = second P - ∑ i, (first P i)^2 / mass P i := by
  rw [value, risk, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold report
  by_cases hm : mass P i = 0
  · simp [hm]
  · field_simp [hm]
    ring

theorem weighted_sq_bound (m u : ℝ) (h : |u| ≤ m / 2) :
    0 ≤ u^2/m ∧ u^2/m ≤ m/4 := by
  have hm : 0 ≤ m := by linarith [abs_nonneg u]
  refine ⟨div_nonneg (sq_nonneg _) hm, ?_⟩
  rcases hm.eq_or_lt with h0 | hp
  · simp [← h0]
  · apply (div_le_iff₀ hp).mpr
    calc
      u^2 = |u|^2 := (sq_abs _).symm
      _ ≤ (m/2)^2 := pow_le_pow_left₀ (abs_nonneg u) h 2
      _ = m/4*m := by ring

theorem continuousOn_weighted_sq {α : Type*} [TopologicalSpace α]
    {s : Set α} {m u : α → ℝ}
    (hm : ContinuousOn m s) (hu : ContinuousOn u s)
    (h : ∀ x ∈ s, |u x| ≤ m x / 2) :
    ContinuousOn (fun x ↦ (u x)^2 / m x) s := by
  intro x hx
  by_cases hmx : m x = 0
  · unfold ContinuousWithinAt
    change Filter.Tendsto _ _ (𝓝 (u x ^ 2 / m x))
    rw [show u x ^ 2 / m x = 0 by simp [hmx]]
    have hlim : Filter.Tendsto (fun y ↦ m y / 4) (nhdsWithin x s) (𝓝 0) := by
      simpa [ContinuousWithinAt, hmx] using (hm x hx).div_const 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (weighted_sq_bound _ _ (h y hy)).1
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (weighted_sq_bound _ _ (h y hy)).2
  · exact ((hu x hx).pow 2).div (hm x hx) hmx

theorem continuousOn_value (K : Set (Moments ι))
    (hb : ∀ P ∈ K, ∀ i, |first P i| ≤ mass P i / 2) :
    ContinuousOn value K := by
  rw [show (value : Moments ι → ℝ) = (fun P ↦ second P - ∑ i, (first P i)^2 / mass P i) from funext value_formula]
  have hsecond : Continuous (second : Moments ι → ℝ) := by
    unfold second
    fun_prop
  refine hsecond.continuousOn.sub (continuousOn_finset_sum _ fun i _ ↦ ?_)
  apply continuousOn_weighted_sq
  · apply Continuous.continuousOn
    unfold mass
    fun_prop
  · apply Continuous.continuousOn
    unfold first
    fun_prop
  · intro P hP
    exact hb P hP i


omit [Fintype ι] in
theorem mass_weighted_sum {J : Type*} [Fintype J]
    (z : J → Moments ι) (w : J → ℝ) (i : ι) :
    mass (∑ j, w j • z j) i = ∑ j, w j * mass (z j) i := by
  simp only [mass, Prod.fst_sum, Finset.sum_apply]
  rfl

omit [Fintype ι] in
theorem bounded_on_hull (s : Set (Moments ι))
    (hb : ∀ P ∈ s, ∀ i, |first P i| ≤ mass P i / 2) :
    ∀ P ∈ convexHull ℝ s, ∀ i, |first P i| ≤ mass P i / 2 := by
  apply convexHull_min hb
  intro P hP Q hQ a b ha hb _
  intro i
  change |a * first P i + b * first Q i| ≤ (a * mass P i + b * mass Q i) / 2
  rw [add_div, mul_div_assoc, mul_div_assoc]
  calc
    _ ≤ |a * first P i| + |b * first Q i| := abs_add_le _ _
    _ = a * |first P i| + b * |first Q i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hP i) ha)
      (mul_le_mul_of_nonneg_left (hQ i) hb)

theorem exists_unique_saddle_of_compact_source (s : Set (Moments ι)) (hs : IsCompact s)
    (Pzero : Moments ι) (hvzero : value Pzero = 0)
    (hb : ∀ P ∈ s, ∀ i, |first P i| ≤ mass P i / 2)
    (hspos : ∀ P ∈ s, P ≠ Pzero → ∀ i, 0 < mass P i)
    (hw : ∃ Q ∈ convexHull ℝ s, 0 < value Q) :
    ∃ P ∈ convexHull ℝ s, (∀ i, 0 < mass P i) ∧
      (∀ Q ∈ convexHull ℝ s, risk Q (report P) ≤ value P) ∧
      (∀ d, value P ≤ risk P d) ∧
      (∀ d, risk P d = value P → d = report P) := by
  classical
  obtain ⟨Q, hQ, hQpos⟩ := hw
  let K := convexHull ℝ s
  have hbound := bounded_on_hull s hb
  obtain ⟨P, hP, hmax⟩ := (convexHull_compact_moments s hs).exists_isMaxOn
    ⟨Q, hQ⟩ (continuousOn_value K hbound)
  have hposP : 0 < value P := hQpos.trans_le (hmax hQ)
  have hn (R : Moments ι) (hR : R ∈ K) (i : ι) : 0 ≤ mass R i := by
    linarith [hbound R hR i, abs_nonneg (first R i)]
  have hPpos (i : ι) : 0 < mass P i := by
    obtain ⟨J, inst, z, w, hz, _, hp, hw, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hP
    letI := inst
    have hex : ∃ j, z j ≠ Pzero := by
      by_contra! hall
      have heq : P = Pzero := by
        rw [← hsum]
        simp only [hall, ← Finset.sum_smul, hw, one_smul]
      rw [heq, hvzero] at hposP
      exact (lt_irrefl (0:ℝ)) hposP
    obtain ⟨j, hj⟩ := hex
    rw [← hsum, mass_weighted_sum]
    apply Finset.sum_pos'
    · intro k _
      exact mul_nonneg (hp k).le (by
        linarith [hb (z k) (hz ⟨k, rfl⟩) i, abs_nonneg (first (z k) i)])
    · exact ⟨j, Finset.mem_univ _, mul_pos (hp j) (hspos _ (hz ⟨j, rfl⟩) hj i)⟩
  exact ⟨P, hP, hPpos, maximizer_is_saddle K (convex_convexHull ℝ s) hP
    (fun _ h ↦ hmax h) hPpos hn⟩

#print axioms maximizer_is_saddle
#print axioms exists_unique_saddle_of_compact_source

end MathProofs.SequentialFiniteSaddle
