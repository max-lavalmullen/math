import MathProofs.CorrelationGapBlockMinimumFiniteBridge
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinimum4
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def z:Coeff:=Minimum4.z
def roots:Fin 4→Triple:=![(0,3,3),(0,4,4),(1,1,1),(1,2,2)]
def point (i:Fin 4):SortedGrid 4:=tripleToGrid (roots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem point_inj:Function.Injective point:=by
  intro i j E
  have H:=congrArg toTriple E
  fin_cases i <;> fin_cases j <;> simp [point,roots,toTriple_tripleToGrid] at H ⊢
theorem exact_value:exactGridValue 4 z=sharpMinValue 4:=by norm_num [exactGridValue,z,sharpMinValue,Minimum3.z,Minimum4.z,Minimum5.z]
theorem pointwise (x:SortedGrid 4):z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0:=by
  have S:=toTriple_sorted x;have B:=toTriple_le x
  generalize E:toTriple x=t at S B ⊢
  rcases t with ⟨i,j,k⟩;rcases S with ⟨ij,jk⟩;rcases B with ⟨hi,hj,hk⟩
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at ij jk
  all_goals norm_num [z,Coeff.R,poly,Minimum3.z,Minimum4.z,Minimum5.z]
theorem at_contact (i:Fin 4):z.R (toTriple (point i)).1 (toTriple (point i)).2.1 (toTriple (point i)).2.2=0:=by
  fin_cases i <;> norm_num [z,Coeff.R,poly,point,roots,toTriple_tripleToGrid,Minimum3.z,Minimum4.z,Minimum5.z]
theorem contact_only (x:SortedGrid 4)(h:z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2=0):
    ∃i,x=point i:=by
  have S:=toTriple_sorted x;have B:=toTriple_le x
  have H:∃i,toTriple x=roots i:=by
    generalize E:toTriple x=t at S B h ⊢
    rcases t with ⟨i,j,k⟩;rcases S with ⟨ij,jk⟩;rcases B with ⟨hi,hj,hk⟩
    interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at ij jk
    all_goals norm_num [z,Coeff.R,poly,Minimum3.z,Minimum4.z,Minimum5.z] at h
    all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
  obtain ⟨i,I⟩:=H
  exact ⟨i,(toTriple_injective 4) (by simpa [point,toTriple_tripleToGrid] using I)⟩
def weight:Fin 4→ℝ:=![5/36,1/12,25/36,1/12]
theorem rigidity (q:Law (Ground 3 4))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 4 ↔ gridProb q=massN point weight:=by
  constructor
  · intro E
    have supp:=minimum_support_set (by decide:0< 4) z (by norm_num [z,Minimum3.z,Minimum4.z,Minimum5.z]) q hq point
      pointwise contact_only (E.trans exact_value.symm)
    have M:=supported_moments (gridProb q) point point_inj supp (gridProb_has_moments (by decide) q hq)
    have A:=M ⟨0,by decide⟩
    have B:=M ⟨1,by decide⟩
    have C:=M ⟨2,by decide⟩
    have D:=M ⟨3,by decide⟩
    norm_num [gridFeature,momentVector,point,roots,toTriple_tripleToGrid,tripleS,tripleD,tripleC,
      Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at A B C D
    apply massN_eq_of_support (gridProb q) point point_inj weight supp
    intro i
    fin_cases i <;> norm_num [weight,point,roots] <;> linarith only [A,B,C,D]
  · intro E
    rw [←exact_value]
    exact minimum_from_massN (by decide) z (by norm_num [z,Minimum3.z,Minimum4.z,Minimum5.z]) q hq point weight at_contact E

#print axioms rigidity
end
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinimum4
