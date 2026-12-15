import MathProofs.ThreeWiseSharp.EvenTVReduction
import MathProofs.ThreeWiseSharp.SixEightSelectors
import MathProofs.CorrelationGapAlmostIndependentDimension

namespace EvenTVBalance
open scoped BigOperators
open Finset
open MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (expect hit productLaw total weight)
noncomputable section

theorem zero_variation_uniform (n : ℕ) (x : Fin n→ℝ) (h : halfVariation n x=0) :
    ∀ i,x i=1/(n:ℝ) := by
  have hz : (∑ i,|x i-1/(n:ℝ)|)=0 := by unfold halfVariation at h; linarith only [h]
  intro i
  have H := (sum_eq_zero_iff_of_nonneg (fun j (_ : j∈univ)=>abs_nonneg (x j-1/(n:ℝ)))).mp hz i (mem_univ _)
  exact sub_eq_zero.mp (abs_eq_zero.mp H)

theorem even_best_full_score (n : ℕ) (hn : 4≤n) (hen : Even n)
    (x : Fin n→ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hs : (∑ i,x i)≤1) :
    ∃ q : Law (Fin n), IsAlmostIndependent x q ∧ expect q (hit univ)=fullScore univ x ∧
      ∀ p : Law (Fin n), IsAlmostIndependent x p → expect p (hit univ)≤expect q (hit univ) := by
  have hcard : 1<Fintype.card (Fin n) := by simp; omega
  obtain ⟨T,q,hT,hmin,rfl,hq,hall⟩ := attaining_shift x hx hcard
  refine ⟨_,hq,?_,fun p hp=>hall p hp univ⟩
  have all := even_atom_min_allOn x hx hs (by simpa using hen)
  have he := le_antisymm (hmin _ all.1) (all.2 _ hT)
  rw [expect_full_hit _ hq.1.mass]
  unfold ParityShift
  rw [parity_noneOn,mul_one,he]
  unfold fullScore
  have hnone : productLaw x noneOn=∏ i,(1-x i) := by simp [productLaw,weight,noneOn]
  have hfull : productLaw x allOn=∏ i,x i := by simp [productLaw,weight,allOn]
  rw [hnone,hfull]
  ring


theorem select6_feasible (l : ℝ) (hl : l≤(5/6:ℝ)) :
    1≤select6 l ∧ select6 l<6 ∧ l≤((6-select6 l:ℕ):ℝ)/6 := by
  unfold select6

  by_cases h3 : l≤(1/2:ℝ)
  · rw [if_pos h3]; norm_num; linarith only [h3]
  · rw [if_neg h3]
    by_cases h2 : l≤(2/3:ℝ)
    · rw [if_pos h2]; norm_num; linarith only [h2]
    · rw [if_neg h2]
      norm_num; linarith only [hl]

theorem exact_profile6 (l : ℝ) (h₀ : 0≤l) (h₁ : l≤(5/6:ℝ)) :
    (∀ x : Fin 6→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
      halfVariation 6 x=l → branchScore 6 (select6 l) l ≤ fullScore univ x) ∧
    (∃ x : Fin 6→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧
       halfVariation 6 x=l ∧ fullScore univ x=branchScore 6 (select6 l) l) := by
  refine ⟨?_,?_⟩
  · intro x hx hs hv
    by_cases h : l=0
    · have H := funext (zero_variation_uniform 6 x (hv.trans h))
      rw [h,H]
      norm_num [select6,branchScore,fullScore,prod_const]
    · have pos : 0<halfVariation 6 x := by rw [hv]; exact lt_of_le_of_ne h₀ (Ne.symm h)
      obtain ⟨k,hk0,hk1,hg,heb⟩:=branch_count_exists 6 (by norm_num) x hx hs pos
      rw [hv] at hg heb
      exact (select6_min k hk0 hk1 l h₀ hg).trans heb
  · obtain ⟨hk0,hk1,hg⟩:=select6_feasible l h₁
    exact branch_attained 6 (select6 l) (by norm_num) hk0 hk1 l h₀ hg


theorem select8_feasible (l : ℝ) (hl : l≤(7/8:ℝ)) :
    1≤select8 l ∧ select8 l<8 ∧ l≤((8-select8 l:ℕ):ℝ)/8 := by
  unfold select8

  by_cases h4 : l≤(1/2:ℝ)
  · rw [if_pos h4]; norm_num; linarith only [h4]
  · rw [if_neg h4]
    by_cases h3 : l≤(5/8:ℝ)
    · rw [if_pos h3]; norm_num; linarith only [h3]
    · rw [if_neg h3]
      by_cases h2 : l≤(3/4:ℝ)
      · rw [if_pos h2]; norm_num; linarith only [h2]
      · rw [if_neg h2]
        norm_num; linarith only [hl]

theorem exact_profile8 (l : ℝ) (h₀ : 0≤l) (h₁ : l≤(7/8:ℝ)) :
    (∀ x : Fin 8→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
      halfVariation 8 x=l → branchScore 8 (select8 l) l ≤ fullScore univ x) ∧
    (∃ x : Fin 8→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧
       halfVariation 8 x=l ∧ fullScore univ x=branchScore 8 (select8 l) l) := by
  refine ⟨?_,?_⟩
  · intro x hx hs hv
    by_cases h : l=0
    · have H := funext (zero_variation_uniform 8 x (hv.trans h))
      rw [h,H]
      norm_num [select8,branchScore,fullScore,prod_const]
    · have pos : 0<halfVariation 8 x := by rw [hv]; exact lt_of_le_of_ne h₀ (Ne.symm h)
      obtain ⟨k,hk0,hk1,hg,heb⟩:=branch_count_exists 8 (by norm_num) x hx hs pos
      rw [hv] at hg heb
      exact (select8_min k hk0 hk1 l h₀ hg).trans heb
  · obtain ⟨hk0,hk1,hg⟩:=select8_feasible l h₁
    exact branch_attained 8 (select8 l) (by norm_num) hk0 hk1 l h₀ hg

#print axioms even_best_full_score
#print axioms exact_profile6
#print axioms exact_profile8
end
end EvenTVBalance
