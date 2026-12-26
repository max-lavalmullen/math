import MathProofs.CorrelationGapBlockMinimumStabilityFamily
import MathProofs.CorrelationGapBlockMinimumFiniteStabilityCore
import MathProofs.CorrelationGapBlockBinaryStability
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def binaryGrid (i:Fin 4):SortedGrid 1:=tripleToGrid (binaryTypes i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem binaryGrid_bij :Function.Bijective binaryGrid:=by
  constructor
  · intro i j E
    apply binaryTypes_inj
    simpa [binaryGrid,toTriple_tripleToGrid] using congrArg toTriple E
  · intro x
    have B:=toTriple_sorted x
    have C:=toTriple_le x
    have H:∃i,toTriple x=binaryTypes i:=by
      generalize E:toTriple x=t at B C ⊢
      rcases t with ⟨i,j,k⟩
      rcases B with ⟨ij,jk⟩
      rcases C with ⟨I,J,K⟩
      interval_cases i <;> interval_cases j <;> interval_cases k
      all_goals first | omega | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
    obtain ⟨i,E⟩:=H
    exact ⟨i,toTriple_injective 1 (by simpa [binaryGrid,toTriple_tripleToGrid] using E.symm)⟩

theorem binaryGrid_sum (f:SortedGrid 1→ℝ): (∑i,f (binaryGrid i))=∑x,f x :=
  (Equiv.ofBijective binaryGrid binaryGrid_bij).sum_comp f

theorem binary_min_gap (q:Law (Ground 3 1))(hq:IsPI q (fun _=>1/3)):
    binaryMass q 3=expect q coverage-sharpMinValue 1:=by
  have P:=gridProd_gap (by decide:0<1) q hq
  rw [←binaryGrid_sum] at P
  norm_num [binaryGrid,binaryTypes,gridProd,gridProb,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at P
  simpa [binaryMass,binaryTypes,sharpMinValue] using P

theorem binary_min_tv_exact (q r:Law (Ground 3 1))(hq:IsPI q (fun _=>1/3))(hr:IsPI r (fun _=>1/3))
    (R:expect r coverage=sharpMinValue 1):
    tvDistance (gridProb q) (gridProb r)=4*(expect q coverage-sharpMinValue 1):=by
  have M (w:Law (Ground 3 1))(hw:IsPI w (fun _=>1/3)):
      binaryMass w 0=1/3-binaryMass w 3 ∧ binaryMass w 1=1/3+3*binaryMass w 3 ∧
        binaryMass w 2=1/3-3*binaryMass w 3:=by
    have H:∀S:Bundle (Ground 3 1),0<w S→∃v,sortedBlockCounts S=binaryTypes v:=fun S _=>binary_all_types S
    obtain ⟨A,B,C,D⟩:=countTypeMass_moments (by decide) w hw binaryTypes binaryTypes_inj H
    norm_num [binaryTypes,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at A B C D
    change countTypeMass w (0,0,0)=1/3-countTypeMass w (1,1,1) ∧
      countTypeMass w (0,0,1)=1/3+3*countTypeMass w (1,1,1) ∧
      countTypeMass w (0,1,1)=1/3-3*countTypeMass w (1,1,1)
    exact ⟨by linarith only [A,B,C,D],by linarith only [A,B,C,D],by linarith only [A,B,C,D]⟩
  have T:0≤binaryMass q 3:=countTypeMass_nonneg hq _
  have G:=binary_min_gap q hq
  have Z:binaryMass r 3=0:=by rw [binary_min_gap r hr,R,sub_self]
  obtain ⟨A,B,C⟩:=M q hq
  obtain ⟨D,E,F⟩:=M r hr
  unfold tvDistance
  rw [←binaryGrid_sum]
  change (∑i:Fin 4,|binaryMass q i-binaryMass r i|)/2=_
  rw [←G]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.succ_zero_eq_one,add_zero]
  -- Use an explicit four-term expansion, keeping the count-mass notation.
  change (|binaryMass q 0-binaryMass r 0|+(|binaryMass q 1-binaryMass r 1|+
    (|binaryMass q 2-binaryMass r 2|+|binaryMass q 3-binaryMass r 3|)))/2=4*binaryMass q 3
  rw [A,B,C,D,E,F,Z]
  have U:1/3-binaryMass q 3-(1/3-0)≤0:=by linarith
  have V:0≤1/3+3*binaryMass q 3-(1/3+3*0):=by linarith
  have W:1/3-3*binaryMass q 3-(1/3-3*0)≤0:=by linarith
  rw [abs_of_nonpos U,abs_of_nonneg V,abs_of_nonpos W]
  simp only [sub_zero,abs_of_nonneg T]
  ring

theorem binary_min_sharp:SharpMinimumTV 1 4:=by
  constructor
  · intro q hq
    obtain ⟨r,hr,R⟩:=(all_sizes_minimum 1 (by decide)).2
    exact ⟨r,hr,R,(binary_min_tv_exact q r hq hr R).le⟩
  · let q:Law (Ground 3 1):=productLaw (fun _=>1/3)
    have hq:IsPI q (fun _=>1/3):=by
      constructor
      · exact ⟨productLaw_nonneg _ (by intro i;norm_num),productLaw_mass _,productLaw_marginal _⟩
      · intro i j ij;exact productLaw_pair _ i j ij
    have E:expect q coverage=(19:ℝ)/27:=by
      unfold q
      have H:=@product_block_coverage 3 1 (by decide) (1/3:ℝ)
      norm_num at H
      exact H
    refine ⟨q,hq,by rw [E];norm_num [sharpMinValue],?_⟩
    intro r hr R
    exact (binary_min_tv_exact q r hq hr R).ge
#print axioms binary_min_tv_exact
#print axioms binary_min_sharp
end
end MathProofs.CorrelationGapBlockGridReduction
