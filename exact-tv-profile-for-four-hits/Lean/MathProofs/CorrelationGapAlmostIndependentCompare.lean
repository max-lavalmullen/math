import MathProofs.CorrelationGapAlmostIndependentLaws
import MathProofs.CorrelationGapFiniteLowMassSharp

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (hit expect bit single empty Admissible HasMarginals
  expect_add expect_scale expect_dirac dirac singletonCompletion singletonCompletion_marginals
  expect_shift normalized_admissible compare_of_hit total union inter)

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Hits (A : Finset I) (S : Bundle I) : Prop := ∃ i ∈ A, S i = true

theorem hits_union (A : Finset I) (S T : Bundle I) :
    Hits A (union S T) ↔ Hits A S ∨ Hits A T := by
  constructor
  · rintro ⟨i,hi,h⟩
    change (S i || T i) = true at h
    rcases Bool.or_eq_true_iff.mp h with hs | ht
    · exact Or.inl ⟨i,hi,hs⟩
    · exact Or.inr ⟨i,hi,ht⟩
  · rintro (⟨i,hi,hs⟩ | ⟨i,hi,ht⟩)
    · exact ⟨i,hi,Bool.or_eq_true_iff.mpr (Or.inl hs)⟩
    · exact ⟨i,hi,Bool.or_eq_true_iff.mpr (Or.inr ht)⟩

theorem hits_inter_imp (A : Finset I) (S T : Bundle I) :
    Hits A (inter S T) → Hits A S ∧ Hits A T := by
  rintro ⟨i,hi,h⟩
  change (S i && T i) = true at h
  obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨⟨i,hi,hs⟩,⟨i,hi,ht⟩⟩

theorem hit_admissible (A : Finset I) : Admissible (hit A) := by
  classical
  refine ⟨MathProofs.CorrelationGapFinite.hit_nonneg A, ?_, ?_⟩
  · intro S T h
    change (if Hits A S then (1:ℝ) else 0) ≤ if Hits A T then 1 else 0
    by_cases hs : Hits A S
    · obtain ⟨i,hi,hsi⟩ := hs
      have ht : Hits A T := ⟨i,hi,h i hsi⟩
      rw [if_pos (show Hits A S from ⟨i,hi,hsi⟩), if_pos ht]
    · rw [if_neg hs]; split <;> norm_num
  · intro S T
    change (if Hits A (union S T) then (1:ℝ) else 0) +
      (if Hits A (inter S T) then 1 else 0) ≤
      (if Hits A S then 1 else 0)+(if Hits A T then 1 else 0)
    simp only [hits_union]
    by_cases hs : Hits A S
    · by_cases ht : Hits A T
      · simp [hs,ht]; split <;> norm_num
      · have hnot : ¬Hits A (inter S T) := fun h => ht ((hits_inter_imp A S T h).2)
        simp [hs,ht,hnot]
    · have hnot : ¬Hits A (inter S T) := fun h => hs ((hits_inter_imp A S T h).1)
      by_cases ht : Hits A T <;> simp [hs,ht,hnot]

theorem hit_single (A : Finset I) (i : I) :
    hit A (single i) = if i ∈ A then 1 else 0 := by
  classical
  have e : Hits A (single i) ↔ i ∈ A := by
    constructor
    · rintro ⟨j,hj,h⟩
      have e : j=i := by simpa [single] using h
      simpa [e] using hj
    · exact fun hi => ⟨i,hi,by simp [single]⟩
  change (if Hits A (single i) then (1:ℝ) else 0) = _
  simp only [e]

theorem hit_empty (A : Finset I) : hit A (empty : Bundle I) = 0 := by
  simp [hit,empty]

theorem expect_singletonCompletion_hit (x : I → ℝ) (A : Finset I) :
    expect (singletonCompletion x) (hit A) = ∑ i ∈ A, x i := by
  classical
  unfold singletonCompletion
  rw [expect_add, expect_scale, expect_dirac, MathProofs.CorrelationGapFinite.expect_pointMix]
  simp only [hit_empty, mul_zero, add_zero, hit_single, mul_ite, mul_one]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem expect_hit_le_marginal_sum {p : Law I} {x : I → ℝ} (hp : HasMarginals p x)
    (A : Finset I) : expect p (hit A) ≤ ∑ i ∈ A, x i := by
  have H (S : Bundle I) : hit A S ≤ ∑ i ∈ A, bit (S i) := by
    have B (i : I) : 0 ≤ bit (S i) := by cases h : S i <;> simp [bit,h]
    unfold hit
    split
    · obtain ⟨i,hi,hsi⟩ := ‹∃ i ∈ A, S i = true›
      have E := Finset.single_le_sum (f := fun i => bit (S i)) (fun i _ => B i) hi
      simpa [bit,hsi] using E
    · exact Finset.sum_nonneg (fun i _ => B i)
  unfold expect
  calc
    _ ≤ ∑ S : Bundle I, p S * (∑ i ∈ A, bit (S i)) :=
      Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (H S) (hp.nonneg S))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact hp.first i

/-- A single simultaneous hit maximizer gives the exact fixed-vector
criterion for every monotone submodular objective at total mass at most one. -/
theorem characterize_sharp_retention
    (x : I → ℝ) (hx : ∀ i, 0≤x i ∧ x i≤1) (hcard : 1 < Fintype.card I)
    (hpos : 0 < total x) (hle : total x ≤ 1) :
    ∃ q, IsAlmostIndependent x q ∧
      (∀ p, IsAlmostIndependent x p → ∀ A, expect p (hit A) ≤ expect q (hit A)) ∧
      ∀ r : ℝ,
        (∀ (f : Bundle I → ℝ) (p : Law I), Admissible f → HasMarginals p x →
          ∃ Q, IsAlmostIndependent x Q ∧ r*expect p f ≤ expect Q f) ↔
        (∀ A : Finset I, r*(∑ i ∈ A, x i) ≤ expect q (hit A)) := by
  obtain ⟨_,q,_,_,_,hq,hmax⟩ := attaining_shift x hx hcard
  refine ⟨q,hq,hmax,?_⟩
  intro r
  constructor
  · intro H A
    obtain ⟨Q,hQ,hh⟩ := H (hit A) (singletonCompletion x) (hit_admissible A)
      (singletonCompletion_marginals x (fun i => (hx i).1) hle)
    rw [expect_singletonCompletion_hit] at hh
    exact hh.trans (hmax Q hQ A)
  · intro H f p hf hp
    refine ⟨q,hq,?_⟩
    by_cases hr : r < 0
    · have hp0 : 0 ≤ expect p f := Finset.sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (hf.1 S))
      have hq0 : 0 ≤ expect q f := Finset.sum_nonneg (fun S _ => mul_nonneg (hq.1.nonneg S) (hf.1 S))
      exact (mul_nonpos_of_nonpos_of_nonneg hr.le hp0).trans hq0
    · have bound := (H Finset.univ).trans (expect_hit_le_marginal_sum hq.1 Finset.univ)
      have hR : r ≤ 1 := by
        change r*total x ≤ total x at bound
        exact (le_div_iff₀ hpos).mpr bound |>.trans_eq (div_self hpos.ne')
      have L := compare_of_hit (le_of_not_gt hr) hp hq.1 H (fun S => f S - f empty)
        (normalized_admissible hf) (sub_self _)
      rw [expect_shift p x hp, expect_shift q x hq.1] at L
      have hF := mul_nonneg (sub_nonneg.mpr hR) (hf.1 empty)
      linarith only [L,hF]

end

#print axioms hit_admissible
#print axioms characterize_sharp_retention

end MathProofs.CorrelationGapAlmostIndependent
