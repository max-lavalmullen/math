import MathProofs.CorrelationGapAlmostIndependentProfile
import MathProofs.CorrelationGapAlmostIndependentProper

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw expect total Admissible HasMarginals)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem erase_min_positive (x : I → ℝ) (hx : ∀ i,0≤x i)
    (hcard : 1 < Fintype.card I) (hs : 0<total x)
    (k : I) (hk : ∀ i, x k≤x i) :
    0 < siteMass x (Finset.univ.erase k) := by
  classical
  let E := Finset.univ.erase k
  have hE : E.Nonempty := by
    rw [← Finset.card_pos]
    change 0 < (Finset.univ.erase k).card
    rw [Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ]
    omega
  have b : 0≤siteMass x E := Finset.sum_nonneg (fun i _ => hx i)
  by_contra hz
  have e : siteMass x E=0 := le_antisymm (not_lt.mp hz) b
  have em (j : I) (hj : j∈E) : x j=0 := by
    have h := Finset.single_le_sum (f:=x) (fun i _ => hx i) hj
    change x j≤siteMass x E at h
    rw [e] at h
    exact le_antisymm h (hx j)
  obtain ⟨j,hj⟩ := hE
  have xk : x k=0 := le_antisymm (by rw [← em j hj]; exact hk j) (hx k)
  have H : siteMass x E + x k = total x :=
    Finset.sum_erase_add Finset.univ x (Finset.mem_univ k)
  rw [e,xk,add_zero] at H
  exact hs.ne' H.symm

/-- All proper-subset tests reduce to the subset obtained by dropping
one coordinate of smallest marginal probability. -/
theorem proper_tests_iff (x : I → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hc : 1<Fintype.card I) (hs0 : 0<total x)
    (k : I) (hk : ∀ i, x k≤x i) (r : ℝ) :
    (∀ A : Finset I, A ≠ Finset.univ → r*siteMass x A≤independentHit x A) ↔
      r≤independentRetention x (Finset.univ.erase k) := by
  classical
  have ep := erase_min_positive x (fun i => (hx i).1) hc hs0 k hk
  constructor
  · intro H
    have E : Finset.univ.erase k ≠ (Finset.univ : Finset I) := by
      intro e
      exact Finset.notMem_erase k _ (e.symm ▸ Finset.mem_univ k)
    unfold independentRetention scalarRetention
    rw [if_neg ep.ne']
    exact (le_div_iff₀ ep).mpr (H _ E)
  · intro H A hA
    have b : 0≤siteMass x A := Finset.sum_nonneg (fun i _ => (hx i).1)
    by_cases z : siteMass x A=0
    · rw [z,mul_zero,zero_mass_zero_hit (fun i => (hx i).1) z]
    · have pos : 0<siteMass x A := lt_of_le_of_ne b (Ne.symm z)
      have h := H.trans (proper_retention_minimum hx k hk hA)
      unfold independentRetention scalarRetention at h
      rw [if_neg z] at h
      exact (le_div_iff₀ pos).mp h

theorem sharp_retention_two_tests
    (x : I → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hc : 1 < Fintype.card I) (hs0 : 0 < total x) (hs1 : total x ≤ 1)
    (k : I) (hk : ∀ i, x k≤x i) :
    ∃ T : Bundle I, parity T = 1 ∧
      (∀ S, parity S = 1 → productLaw x T ≤ productLaw x S) ∧
      ∀ r : ℝ,
        (∀ (f : Bundle I → ℝ) (p : Law I), Admissible f → HasMarginals p x →
          ∃ q, IsAlmostIndependent x q ∧ r*expect p f≤expect q f) ↔
        (r*total x≤1-productLaw x noneOn+productLaw x T) ∧
          r≤independentRetention x (Finset.univ.erase k) := by
  obtain ⟨T,hp,hm,H⟩ := sharp_retention_profile x hx hc hs0 hs1
  refine ⟨T,hp,hm,fun r=> (H r).trans ?_⟩
  exact and_congr_right (fun _ => proper_tests_iff x hx hc hs0 k hk r)

end
#print axioms sharp_retention_two_tests

end MathProofs.CorrelationGapAlmostIndependent
