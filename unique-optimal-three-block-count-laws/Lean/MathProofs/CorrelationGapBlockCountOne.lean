import MathProofs.CorrelationGapBlockGridOne
import MathProofs.CorrelationGapBlockCountUniqueness
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def oneTypes:Fin 3→Triple:=![(0,0,0),(0,0,1),(1,1,1)]
def oneMass:Fin 3→ℝ:=![2/9,2/3,1/9]
theorem oneTypes_inj:Function.Injective oneTypes:=by
  intro u v E
  fin_cases u <;> fin_cases v <;> norm_num [oneTypes] at E ⊢
theorem oneGrid : GridNonneg 1 0 0 0 1 3:=by
  intro i j k hi hj hk
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num [poly]
theorem one_zero_type (i j k:ℕ)(ij:i ≤ j)(jk:j ≤ k)(Z:ZeroAt 1 0 0 0 1 3 i j k):
    ∃v,(i,j,k)=oneTypes v:=by
  rcases Z with ⟨I,J,K,Z⟩
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num [poly] at Z ij jk
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
structure OneCountLaw (q:Law (Ground 3 1)):Prop where
  support:∀S:Bundle (Ground 3 1),0 < q S→∃v,sortedBlockCounts S=oneTypes v
  mass_eq:∀v,countTypeMass q (oneTypes v)=oneMass v
  other_zero:∀x:Triple,(∀v,x≠oneTypes v)→countTypeMass q x=0
theorem optimal_count_law_one (q:Law (Ground 3 1))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 1):OneCountLaw q:=by
  have E':expect q coverage=exactGridValue 1 ⟨0,0,0,1,3⟩:=by rw [E,optimum_one];norm_num [exactGridValue]
  have H:∀S:Bundle (Ground 3 1),0 < q S→∃v,sortedBlockCounts S=oneTypes v:=by
    intro S hS
    have Z:=sortedCounts_zero (by decide) (⟨0,0,0,1,3⟩:Coeff) q hq (by norm_num) oneGrid E' S hS
    have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
    change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
    exact one_zero_type _ _ _ B.1 B.2 Z
  have M:=countTypeMass_moments (by decide) q hq oneTypes oneTypes_inj H
  rcases M with ⟨A,B,C,D⟩
  norm_num [oneTypes,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at A B C D
  refine ⟨H,?_,?_⟩
  · intro v;fin_cases v <;> norm_num [oneTypes,oneMass,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> linarith only [A,B,C,D]
  · intro x hx
    exact other_count_type_mass_zero q hq oneTypes H x hx
theorem one_count_law_attained:∃q,IsPI q (fun _=>1/3)∧expect q coverage=threeOpt 1∧OneCountLaw q:=by
  have E:=lawOne_coverage.trans optimum_one.symm
  exact ⟨lawOne,lawOne_PI,E,optimal_count_law_one lawOne lawOne_PI E⟩
#print axioms optimal_count_law_one
#print axioms one_count_law_attained
end
end MathProofs.CorrelationGapBlockGridReduction
