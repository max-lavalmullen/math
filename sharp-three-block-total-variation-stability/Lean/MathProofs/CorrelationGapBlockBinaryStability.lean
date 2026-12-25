import MathProofs.CorrelationGapBlockCountClassification
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def binaryTypes:Fin 4→Triple:=![(0,0,0),(0,0,1),(0,1,1),(1,1,1)]
def binaryMass (q:Law (Ground 3 1))(i:Fin 4):ℝ:=countTypeMass q (binaryTypes i)
def binaryOptMass:Fin 4→ℝ:=![2/9,2/3,0,1/9]
theorem binaryTypes_inj:Function.Injective binaryTypes:=by intro i j H;fin_cases i <;> fin_cases j <;> norm_num [binaryTypes] at H ⊢
theorem binary_all_types (S:Bundle (Ground 3 1)):∃v,sortedBlockCounts S=binaryTypes v:=by
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  have C:=sort_triple_le (blockCount_le S 0) (blockCount_le S 1) (blockCount_le S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1∧(sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  change (sortedBlockCounts S).1≤1∧(sortedBlockCounts S).2.1≤1∧(sortedBlockCounts S).2.2≤1 at C
  generalize E:sortedBlockCounts S=x at B C ⊢
  rcases x with ⟨i,j,k⟩
  rcases B with ⟨ij,jk⟩
  rcases C with ⟨I,J,K⟩
  interval_cases i <;> interval_cases j <;> interval_cases k
  all_goals first | omega | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem binary_stability (q:Law (Ground 3 1))(hq:IsPI q (fun _=>1/3)):
    (∑i,|binaryMass q i-binaryOptMass i|)/2=4*(threeOpt 1-expect q coverage):=by
  have H:∀S:Bundle (Ground 3 1),0 < q S→∃v,sortedBlockCounts S=binaryTypes v:=fun S _=>binary_all_types S
  have M:=countTypeMass_moments (by decide) q hq binaryTypes binaryTypes_inj H
  rcases M with ⟨A,B,C,D⟩
  norm_num [binaryTypes,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at A B C D
  let t:=countTypeMass q (0,1,1)
  have T:0 ≤ t:=countTypeMass_nonneg hq _
  have F0:countTypeMass q (0,0,0)=2/9+t/3:=by unfold t;linarith only [A,B,C,D]
  have F1:countTypeMass q (0,0,1)=2/3-t:=by unfold t;linarith only [A,B,C,D]
  have F3:countTypeMass q (1,1,1)=1/9-t/3:=by unfold t;linarith only [A,B,C,D]
  let z:Coeff:=⟨0,0,0,1,3⟩
  have E:=countTypeMass_regroup q hq binaryTypes binaryTypes_inj H (fun x=>z.R x.1 x.2.1 x.2.2)
  have G:expect q (fun S=>z.R (sortedBlockCounts S).1 (sortedBlockCounts S).2.1 (sortedBlockCounts S).2.2)=
      expect q (fun S=>z.R (rawVec S 0) (rawVec S 1) (rawVec S 2)):=by
    congr 1;funext S;unfold sortedBlockCounts;rw [sort_triple_poly];rfl
  rw [G,rawResidual_expect (by decide) z q hq] at E
  norm_num [binaryTypes,z,Coeff.R,poly,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at E
  have Gap:threeOpt 1-expect q coverage=t/3:=by rw [optimum_one];unfold t;linarith only [E]
  rw [Gap]
  norm_num [binaryMass,binaryOptMass,binaryTypes,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  rw [F0,F1,F3]
  change ( |2/9+t/3-2/9| + (|2/3-t-2/3| + (|t| + |1/9-t/3-1/9|)) )/2=4*(t/3)
  have P:2/9+t/3-2/9≥0:=by linarith
  have Q:2/3-t-2/3≤0:=by linarith
  have R:1/9-t/3-1/9≤0:=by linarith
  rw [abs_of_nonneg P,abs_of_nonpos Q,abs_of_nonneg T,abs_of_nonpos R]
  ring
theorem binary_stability_nontrivial:∃q:Law (Ground 3 1),IsPI q (fun _=>1/3)∧
    0 < threeOpt 1-expect q coverage∧
    (∑i,|binaryMass q i-binaryOptMass i|)/2=4*(threeOpt 1-expect q coverage):=by
  let q:Law (Ground 3 1):=productLaw (fun _=>1/3)
  have hq:IsPI q (fun _=>1/3):=by
    constructor
    · exact ⟨productLaw_nonneg _ (by intro i;norm_num),productLaw_mass _,productLaw_marginal _⟩
    · intro i j ij;exact productLaw_pair _ i j ij
  have E:expect q coverage=(19:ℝ)/27:=by
    unfold q
    -- Direct finite three-bit evaluation via the independent product coverage.
    have H:=@product_block_coverage 3 1 (by decide) (1/3:ℝ)
    norm_num at H
    exact H
  refine ⟨q,hq,?_,binary_stability q hq⟩
  rw [optimum_one,E]
  norm_num
#print axioms binary_stability
#print axioms binary_stability_nontrivial
end
end MathProofs.CorrelationGapBlockGridReduction
