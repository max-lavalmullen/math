import MathProofs.ThreeWiseFour.BoxCap
import MathProofs.ThreeWiseEquality.RaySeparation

namespace MathProofs.ConcaveCoverage.Box

open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit pointMix)

noncomputable section

def properThree : Finset I := {0,1,2}

def thirds : RV := fun i => if i.val=3 then 0 else 1/3

theorem properThree_ne : properThree ≠ (univ : Finset I) := by decide +kernel

theorem thirds_box : ∀ i : I, 0≤thirds i ∧ thirds i≤1 := by
  intro i
  fin_cases i <;> norm_num [thirds]

theorem thirds_comparator : HasMarginals (pointMix thirds) thirds := by
  refine ⟨?_,?_,?_⟩
  · intro S
    exact sum_nonneg (fun i _ => mul_nonneg (thirds_box i).1 (CorrelationGapFinite.dirac_nonneg _ _))
  · rw [← CorrelationGapFinite.expect_const_one, CorrelationGapFinite.expect_pointMix]
    norm_num [Fin.sum_univ_four,thirds]
  · intro i
    exact CorrelationGapFinite.pointMix_marginal thirds i

theorem thirds_comparator_hit : expect (pointMix thirds) (hit properThree) = 1 := by
  rw [CorrelationGapFinite.pointMix_hit]
  unfold properThree
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [thirds]

theorem thirds_threewise_hit (q : Law I) (hq : IsAlmostIndependent thirds q) :
    expect q (hit properThree) = 19/27 := by
  obtain ⟨c,rfl⟩ := hq.eq_shift
  rw [expect_hit_proper_shift thirds c properThree_ne, CorrelationGapFinite.productLaw_hit]
  unfold properThree
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num [thirds]

theorem no_larger_proper_hit (r : ℝ) (q : Law I) (hq : IsAlmostIndependent thirds q)
    (h : r * expect (pointMix thirds) (hit properThree) ≤ expect q (hit properThree)) :
    r ≤ 19/27 := by
  simpa [thirds_comparator_hit,thirds_threewise_hit q hq] using h


theorem properThree_ray : rayPay 15 = hit properThree := by
  have h : ∀ j : M, MathProofs.ThreeWiseFour.Cone.ExactRayOrbits.rays 15 j = capInt 7 1 j := by
    decide +kernel
  unfold rayPay
  rw [funext h,capInt_value]
  change maskRank (maskSet 7) 1 = hit properThree
  rw [maskRank_one]
  have hs : maskSet 7 = properThree := by decide +kernel
  rw [hs]

theorem no_larger_nonfull_coefficient (r : ℝ)
    (H : ∀ j : Fin 41, j≠16 →
      ∀ x : RV, (∀ i,0≤x i ∧ x i≤1) →
        ∀ p : Unrestricted, HasMarginals p x →
          ∃ q : Law I, IsAlmostIndependent x q ∧ r*expect p (rayPay j) ≤ expect q (rayPay j)) :
    r ≤ 19/27 := by
  obtain ⟨q,hq,h⟩ := H 15 (by decide) thirds thirds_box (pointMix thirds) thirds_comparator
  exact no_larger_proper_hit r q hq (by simpa [properThree_ray] using h)

#print axioms thirds_comparator
#print axioms no_larger_proper_hit
#print axioms no_larger_nonfull_coefficient
end
end MathProofs.ConcaveCoverage.Box
