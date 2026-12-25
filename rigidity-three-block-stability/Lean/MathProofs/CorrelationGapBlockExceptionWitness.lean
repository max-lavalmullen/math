import MathProofs.CorrelationGapBlockExceptionDual
import MathProofs.CorrelationGapBlockGridSharpStability
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

def witnessTypes:Fin 4→Triple:=![(0,0,10),(3,3,4),(4,4,4),(12,12,12)]
def witnessGrid (i:Fin 4):SortedGrid 12:=
  tripleToGrid (witnessTypes i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessWeights:Fin 4→ℝ:=![34/429,32/429,5/6,1/78]
def witnessP:SortedGrid 12→ℝ:=basisMass witnessGrid witnessWeights
theorem witnessGrid_inj:Function.Injective witnessGrid:=by
  intro i j E
  have H:=congrArg toTriple E
  change witnessTypes i=witnessTypes j at H
  fin_cases i <;> fin_cases j <;> norm_num [witnessTypes] at H ⊢
theorem witness_nonneg (x:SortedGrid 12):0≤witnessP x:=by
  unfold witnessP basisMass
  apply sum_nonneg
  intro i _
  apply mul_nonneg
  · fin_cases i <;> norm_num [witnessWeights]
  · unfold pointMass;split_ifs <;> norm_num
theorem witness_moments:GridMoments witnessP:=by
  intro i
  unfold witnessP
  rw [basisMass_weighted_sum]
  fin_cases i <;> norm_num [gridFeature,momentVector,witnessGrid,toTriple_tripleToGrid,witnessTypes,witnessWeights,
    tripleS,tripleD,tripleC,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_cost:∑x,witnessP x*gridCost coeff x=1/34749:=by
  unfold witnessP
  rw [basisMass_weighted_sum]
  norm_num [gridCost,coeff,integerCoeff,Coeff.R,poly,witnessGrid,toTriple_tripleToGrid,witnessTypes,witnessWeights,
    Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_root_mass (i:Fin 5):witnessP (exGrid i)=(![0,34/429,5/6,0,1/78]:Fin 5→ℝ) i:=by
  unfold witnessP basisMass pointMass
  fin_cases i <;> norm_num [exGrid,witnessGrid,witnessTypes,exceptionTypes,witnessWeights,Fin.sum_univ_succ,
    tripleToGrid,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_off:exOff witnessP=32/429:=by
  classical
  have E:∀x,(if ∃i,x=exGrid i then 0 else witnessP x)=
       witnessP x*(if ∃i,x=exGrid i then 0 else 1):=by intro x;split_ifs <;> simp
  unfold exOff
  simp_rw [E,witnessP]
  rw [basisMass_weighted_sum]
  norm_num [witnessGrid,exGrid,witnessTypes,exceptionTypes,witnessWeights,Fin.sum_univ_succ,tripleToGrid,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Fin.exists_fin_succ]
def witnessSign:Fin 5→ℝ:=![-1,1,29/189,-1,1]
theorem witnessSign_bound (i:Fin 5):|witnessSign i|≤1:=by
  fin_cases i <;> norm_num [witnessSign,abs_of_nonneg (by norm_num : (0:ℝ)≤29/189)]
theorem witness_lower (t:ℝ):
    208/1701≤tvDistance witnessP (exMass t):=by
  have TV:=ex_tv witnessP witness_nonneg t
  rw [witness_off] at TV
  have A:∑i,witnessSign i*(witnessP (exGrid i)-exceptionWeights t i)≤
      ∑i,|witnessP (exGrid i)-exceptionWeights t i|:=by
    apply sum_le_sum
    intro i _
    calc
      _ ≤ |witnessSign i*(witnessP (exGrid i)-exceptionWeights t i)|:=le_abs_self _
      _ = |witnessSign i| * |witnessP (exGrid i)-exceptionWeights t i|:=abs_mul _ _
      _ ≤ _ :=by simpa using (mul_le_mul_of_nonneg_right (witnessSign_bound i) (abs_nonneg (witnessP (exGrid i)-exceptionWeights t i)))
  have E:∑i,witnessSign i*(witnessP (exGrid i)-exceptionWeights t i)=
        2*(208/1701:ℝ)-32/429:=by
    simp_rw [witness_root_mass]
    norm_num [witnessSign,exceptionWeights,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring
  linarith only [A,E,TV]
theorem exceptional_lower:
    ∃q:Law (Ground 3 12),IsPI q (fun _=>1/3)∧0<threeOpt 12-expect q coverage∧
    ∀q':Law (Ground 3 12),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt 12→
      (29744/7)*(threeOpt 12-expect q coverage)≤tvDistance (gridProb q) (gridProb q'):=by
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1<12) witnessP witness_nonneg witness_moments
  have G:=gridCost_gap (by decide:0<12) coeff (by norm_num [coeff,integerCoeff]) q hq
  rw [E,witness_cost,←exact_at_12] at G
  refine ⟨q,hq,by rw [←G];norm_num,?_⟩
  intro q' hq' H
  have F:=exceptional_law q' hq' H
  rw [E,exLaw_eq _ _ F,←G]
  norm_num
  exact witness_lower _
#print axioms exceptional_lower
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
