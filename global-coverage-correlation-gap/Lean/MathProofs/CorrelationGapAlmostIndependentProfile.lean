import MathProofs.CorrelationGapAlmostIndependentCompare

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw hit expect total Admissible HasMarginals
  productLaw_hit)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A closed finite set of tests for sharp low-mass retention.
The full-set test uses the least even atom; all proper-set tests
are ordinary independent hit probabilities. -/
theorem sharp_retention_profile (x : I → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hc : 1 < Fintype.card I) (hs0 : 0 < total x) (hs1 : total x ≤ 1) :
    ∃ T : Bundle I, parity T = 1 ∧
      (∀ S, parity S = 1 → productLaw x T ≤ productLaw x S) ∧
      ∀ r : ℝ,
        (∀ (f : Bundle I → ℝ) (p : Law I), Admissible f → HasMarginals p x →
          ∃ q, IsAlmostIndependent x q ∧ r*expect p f≤expect q f)
          ↔
        (r*total x≤1-productLaw x noneOn+productLaw x T) ∧
          ∀ A : Finset I, A ≠ Finset.univ →
            r*(∑ i ∈ A,x i) ≤ 1-∏ i ∈ A,(1-x i) := by
  obtain ⟨T,Q,ht,hmin,hq,hqi,hmax⟩ := attaining_shift x hx hc
  obtain ⟨q,qI,qMax,sharp⟩ := characterize_sharp_retention x hx hc hs0 hs1
  have eq A : expect q (hit A) = expect Q (hit A) :=
    le_antisymm (hmax q qI A) (qMax Q hqi A)
  have full : expect Q (hit Finset.univ) = 1-productLaw x noneOn+productLaw x T := by
    rw [expect_full_hit Q hqi.1.mass,hq]
    simp only [ParityShift,parity_noneOn,mul_one]
    ring
  have proper (A : Finset I) (hA : A ≠ Finset.univ) :
      expect Q (hit A) = 1-∏ i∈A,(1-x i) := by
    rw [hq,expect_hit_proper_shift x _ hA,productLaw_hit]
  refine ⟨T,ht,hmin,?_⟩
  intro r
  rw [sharp]
  constructor
  · intro HH
    refine ⟨?_,?_⟩
    · have h := HH Finset.univ
      rw [eq,full] at h
      exact h
    · intro A hA
      rw [← proper A hA,← eq]
      exact HH A
  · rintro ⟨Hfull,Hproper⟩ A
    rw [eq A]
    by_cases hA : A = Finset.univ
    · rw [hA,full]
      exact Hfull
    · rw [proper A hA]
      exact Hproper A hA

end

#print axioms sharp_retention_profile

end MathProofs.CorrelationGapAlmostIndependent
