import MathProofs.ThreeWiseFour.BoxCap

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals total hit single marginal)
noncomputable section

theorem count_expect (x : RV) (p : MathProofs.ThreeWiseFour.Bits.Law)
    (hp : HasMarginals p x) : expect p (fun S => (ones S : ℝ)) = total x := by
  have hh (S : Bundle I) : ((ones S : ℕ) : ℝ)=∑ i,CorrelationGapFinite.bit (S i) := by
    unfold ones
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    cases h : S i <;> simp [Bool.toNat,CorrelationGapFinite.bit]
  unfold CorrelationGapFinite.expect total
  simp_rw [hh, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => hp.first i)

theorem positive_hit_at_one_singleton (x : RV) (p : MathProofs.ThreeWiseFour.Bits.Law)
    (hp : HasMarginals p x) (hs : total x=1) (hh : expect p (hit univ)=1) :
    (∀ S, p S≠0 → ∃ i, S=single i) ∧ (∀ i,p (single i)=x i) := by
  classical
  have hnone : p noneOn = 0 := by
    rw [expect_full_hit p hp.mass] at hh
    linarith only [hh]
  let a : Bundle I → ℝ := fun S => p S*((ones S:ℝ)-hit univ S)
  have an (S : Bundle I) : 0≤a S := by
    apply mul_nonneg (hp.nonneg S) (sub_nonneg.mpr _)
    rw [← truncatedRank_one]
    unfold truncatedRank
    exact_mod_cast min_le_right 1 (ones S)
  have az : ∑ S,a S=0 := by
    simp only [a,mul_sub,Finset.sum_sub_distrib]
    have h := count_expect x p hp
    unfold CorrelationGapFinite.expect at h hh
    rw [h,hs,hh,sub_self]
  have av (S : Bundle I) : a S=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => an S)).mp az S (mem_univ _)
  have hsupport (S : Bundle I) (hS : p S ≠ 0) : ∃ i, S=single i := by
    have hval : ((ones S:ℕ):ℝ)=hit univ S :=
      sub_eq_zero.mp ((mul_eq_zero.mp (av S)).resolve_left hS)
    have hle : ones S≤1 := by
      rw [← truncatedRank_one] at hval
      unfold truncatedRank at hval
      have hv : ones S = min 1 (ones S) := by exact_mod_cast hval
      exact hv.le.trans (min_le_left _ _)
    have help : ∀ S : Bundle I, ones S ≤ 1 → S = noneOn ∨ ∃ i, S=single i := by
      decide +kernel
    exact (help S hle).resolve_left (fun h => hS (h ▸ hnone))
  refine ⟨hsupport,fun i => ?_⟩
  have hterm (S : Bundle I) : p S*CorrelationGapFinite.bit (S i) = if S=single i then p (single i) else 0 := by
    by_cases h : S=single i
    · simp [h,CorrelationGapFinite.bit,single]
    · rw [if_neg h]
      by_cases hzero : p S=0
      · simp [hzero]
      · obtain ⟨j,rfl⟩ := hsupport S hzero
        have hne : i≠j := by intro he; subst j; exact h rfl
        simp [CorrelationGapFinite.bit,single,hne]
  have hfi := hp.first i
  unfold marginal CorrelationGapFinite.expect at hfi
  simp_rw [hterm] at hfi
  simpa using hfi

#print axioms positive_hit_at_one_singleton
end
end MathProofs.ConcaveCoverage.Box
