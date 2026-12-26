import MathProofs.CorrelationGapBlockCountLawAll
import MathProofs.CorrelationGapBlockCountExceptional
import MathProofs.CorrelationGapBlockCountOne
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

theorem same_type_masses_of_count_laws {L:ℕ}{q p:Law (Ground 3 L)}
    {counts:Fin 4→Fin 3→ℕ}{w:Fin 4→ℝ}{W:ℝ}
    (A:CountLawResult q counts w W)(B:CountLawResult p counts w W):
    ∀x:Triple,countTypeMass q x=countTypeMass p x:=by
  intro x
  by_cases H:∃ v,x=sortedAtom counts v
  · obtain ⟨v,rfl⟩:=H
    rw [A.mass_eq,B.mass_eq]
  · have K:∀v,x≠sortedAtom counts v:=by intro v h;exact H ⟨v,h⟩
    rw [A.other_zero x K,B.other_zero x K]
theorem same_type_masses_of_one_laws {q p:Law (Ground 3 1)}
    (A:OneCountLaw q)(B:OneCountLaw p):
    ∀x:Triple,countTypeMass q x=countTypeMass p x:=by
  intro x
  by_cases H:∃ v,x=oneTypes v
  · obtain ⟨v,rfl⟩:=H
    rw [A.mass_eq,B.mass_eq]
  · have K:∀v,x≠oneTypes v:=by intro v h;exact H ⟨v,h⟩
    rw [A.other_zero x K,B.other_zero x K]
theorem unique_sorted_count_distribution (L:ℕ)(hL:0 < L)(h12:L ≠ 12)
    (q p:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))(hp:IsPI p (fun _=>1/3))
    (Eq:expect q coverage=threeOpt L)(Ep:expect p coverage=threeOpt L):
    ∀x:Triple,countTypeMass q x=countTypeMass p x:=by
  by_cases O:L=1
  · subst L
    exact same_type_masses_of_one_laws (optimal_count_law_one q hq Eq) (optimal_count_law_one p hp Ep)
  by_cases S:L < 72
  · exact same_type_masses_of_count_laws (small_optimal_count_law L (by omega) S h12 q hq Eq)
      (small_optimal_count_law L (by omega) S h12 p hp Ep)
  · exact same_type_masses_of_count_laws (large_optimal_count_law L (by omega) q hq Eq)
      (large_optimal_count_law L (by omega) p hp Ep)
theorem nonunique_sorted_count_distribution_at_twelve:
    ∃q p:Law (Ground 3 12),IsPI q (fun _=>1/3)∧IsPI p (fun _=>1/3)∧
      expect q coverage=threeOpt 12∧expect p coverage=threeOpt 12∧
      countTypeMass q (12,12,12)≠countTypeMass p (12,12,12):=by
  refine ⟨Small12.lawLo,Small12.lawHi,Small12.lawLo_PI,Small12.lawHi_PI,Small12.lawLo_opt,Small12.lawHi_opt,?_⟩
  rw [Small12.lawLo_full,Small12.lawHi_full]
  norm_num
#print axioms unique_sorted_count_distribution
#print axioms nonunique_sorted_count_distribution_at_twelve
end
end MathProofs.CorrelationGapBlockGridReduction
