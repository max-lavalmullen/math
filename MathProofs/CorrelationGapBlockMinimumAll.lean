import MathProofs.CorrelationGapBlockMinimumBridge
import MathProofs.CorrelationGapBlockBinaryDistanceRange
import MathProofs.CorrelationGapBlockMinimumWitness0
import MathProofs.CorrelationGapBlockMinimumWitness1
import MathProofs.CorrelationGapBlockMinimumWitness2
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem minimum_one:SharpMinimumCoverage 1 (2/3):=by
  constructor
  · intro q hq;have H:=(binary_gap_cap q hq).2;rw [optimum_one] at H;linarith
  · exact ⟨binaryFar,binaryFar_PI,binaryFar_coverage⟩
#print axioms minimum_one
namespace Minimum2
def z:Coeff:=⟨(0/1),(0/1),(0/1),(0/1),1⟩
def roots:Fin 4→Triple:=![(0,0,0),(0,1,1),(0,2,2),(0,0,0)]
def weight:Fin 4→ℝ:=![(1/6),(2/3),(1/6),(0/1)]
def point (i:Fin 4):SortedGrid 2:=tripleToGrid (roots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem pointwise (x:SortedGrid 2):z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0:=by
  have S:=toTriple_sorted x;have B:=toTriple_le x
  generalize E:toTriple x=t at S B ⊢
  rcases t with ⟨i,j,k⟩;rcases S with ⟨ij,jk⟩;rcases B with ⟨hi,hj,hk⟩
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at ij jk
  all_goals norm_num [z,Coeff.R,poly]
theorem at_contact (i:Fin 4):z.R (toTriple (point i)).1 (toTriple (point i)).2.1 (toTriple (point i)).2.2=0:=by
  fin_cases i <;> norm_num [z,Coeff.R,poly,point,roots,toTriple_tripleToGrid]
theorem moments:GridMoments (basisMass point weight):=by
  intro j;rw [basisMass_weighted_sum]
  fin_cases j <;> norm_num [gridFeature,momentVector,point,roots,weight,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero]
theorem minimum:SharpMinimumCoverage 2 (2/3):=by
  have H:=sharp_minimum_from_grid 2 (by decide) z (by norm_num [z]) point weight
    (by intro i;fin_cases i <;> norm_num [weight]) moments pointwise at_contact
  norm_num [exactGridValue,z] at H;exact H
#print axioms minimum
end Minimum2
namespace Minimum3
def z:Coeff:=⟨(0/1),(0/1),(-1/3),(2/3),1⟩
def roots:Fin 4→Triple:=![(0,1,1),(0,3,3),(1,1,1),(0,1,1)]
def weight:Fin 4→ℝ:=![(1/2),(1/6),(1/3),(0/1)]
def point (i:Fin 4):SortedGrid 3:=tripleToGrid (roots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem pointwise (x:SortedGrid 3):z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0:=by
  have S:=toTriple_sorted x;have B:=toTriple_le x
  generalize E:toTriple x=t at S B ⊢
  rcases t with ⟨i,j,k⟩;rcases S with ⟨ij,jk⟩;rcases B with ⟨hi,hj,hk⟩
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at ij jk
  all_goals norm_num [z,Coeff.R,poly]
theorem at_contact (i:Fin 4):z.R (toTriple (point i)).1 (toTriple (point i)).2.1 (toTriple (point i)).2.2=0:=by
  fin_cases i <;> norm_num [z,Coeff.R,poly,point,roots,toTriple_tripleToGrid]
theorem moments:GridMoments (basisMass point weight):=by
  intro j;rw [basisMass_weighted_sum]
  fin_cases j <;> norm_num [gridFeature,momentVector,point,roots,weight,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero]
theorem minimum:SharpMinimumCoverage 3 (55/81):=by
  have H:=sharp_minimum_from_grid 3 (by decide) z (by norm_num [z]) point weight
    (by intro i;fin_cases i <;> norm_num [weight]) moments pointwise at_contact
  norm_num [exactGridValue,z] at H;exact H
#print axioms minimum
end Minimum3
namespace Minimum4
def z:Coeff:=⟨(-5/2),(35/48),(-31/48),(13/12),1⟩
def roots:Fin 4→Triple:=![(0,3,3),(0,4,4),(1,1,1),(1,2,2)]
def weight:Fin 4→ℝ:=![(5/36),(1/12),(25/36),(1/12)]
def point (i:Fin 4):SortedGrid 4:=tripleToGrid (roots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem pointwise (x:SortedGrid 4):z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0:=by
  have S:=toTriple_sorted x;have B:=toTriple_le x
  generalize E:toTriple x=t at S B ⊢
  rcases t with ⟨i,j,k⟩;rcases S with ⟨ij,jk⟩;rcases B with ⟨hi,hj,hk⟩
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at ij jk
  all_goals norm_num [z,Coeff.R,poly]
theorem at_contact (i:Fin 4):z.R (toTriple (point i)).1 (toTriple (point i)).2.1 (toTriple (point i)).2.2=0:=by
  fin_cases i <;> norm_num [z,Coeff.R,poly,point,roots,toTriple_tripleToGrid]
theorem moments:GridMoments (basisMass point weight):=by
  intro j;rw [basisMass_weighted_sum]
  fin_cases j <;> norm_num [gridFeature,momentVector,point,roots,weight,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero]
theorem minimum:SharpMinimumCoverage 4 (1573/2304):=by
  have H:=sharp_minimum_from_grid 4 (by decide) z (by norm_num [z]) point weight
    (by intro i;fin_cases i <;> norm_num [weight]) moments pointwise at_contact
  norm_num [exactGridValue,z] at H;exact H
#print axioms minimum
end Minimum4
namespace Minimum5
def z:Coeff:=⟨(-2/1),(9/20),(-13/20),(6/5),1⟩
def roots:Fin 4→Triple:=![(0,4,4),(0,5,5),(1,1,1),(1,2,2)]
def weight:Fin 4→ℝ:=![(1/15),(1/15),(4/15),(3/5)]
def point (i:Fin 4):SortedGrid 5:=tripleToGrid (roots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem pointwise (x:SortedGrid 5):z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0:=by
  have S:=toTriple_sorted x;have B:=toTriple_le x
  generalize E:toTriple x=t at S B ⊢
  rcases t with ⟨i,j,k⟩;rcases S with ⟨ij,jk⟩;rcases B with ⟨hi,hj,hk⟩
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at ij jk
  all_goals norm_num [z,Coeff.R,poly]
theorem at_contact (i:Fin 4):z.R (toTriple (point i)).1 (toTriple (point i)).2.1 (toTriple (point i)).2.2=0:=by
  fin_cases i <;> norm_num [z,Coeff.R,poly,point,roots,toTriple_tripleToGrid]
theorem moments:GridMoments (basisMass point weight):=by
  intro j;rw [basisMass_weighted_sum]
  fin_cases j <;> norm_num [gridFeature,momentVector,point,roots,weight,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero]
theorem minimum:SharpMinimumCoverage 5 (86/125):=by
  have H:=sharp_minimum_from_grid 5 (by decide) z (by norm_num [z]) point weight
    (by intro i;fin_cases i <;> norm_num [weight]) moments pointwise at_contact
  norm_num [exactGridValue,z] at H;exact H
#print axioms minimum
end Minimum5
def sharpMinValue (L:ℕ):ℝ :=
 if L=1 then 2/3 else if L=2 then 2/3 else if L=3 then (55/81) else if L=4 then (1573/2304) else if L=5 then (86/125) else
 let m:ℝ:=(L/3:ℕ)
 2/3+(if L%3=0 then m^3*(9*m-5)/(3*(3*m+1)) else
     if L%3=1 then m^2*(3*m+1)*(18*m^2-m-3)/(9*(2*m+1)*(3*m-1)) else
     m*(3*m+2)*(9*m^2+8*m+4)/(3*(9*m+4)))/(L:ℝ)^3
theorem all_sizes_minimum (L:ℕ)(hL:0< L):SharpMinimumCoverage L (sharpMinValue L):=by
  by_cases H:L< 6
  · interval_cases L
    · norm_num [sharpMinValue];exact minimum_one
    · norm_num [sharpMinValue];exact Minimum2.minimum
    · norm_num [sharpMinValue];exact Minimum3.minimum
    · norm_num [sharpMinValue];exact Minimum4.minimum
    · norm_num [sharpMinValue];exact Minimum5.minimum
  · let m:=L/3
    have hm:2≤ m:=by dsimp [m];omega
    have R:L=3*m+L%3:=by dsimp [m];omega
    have I:L%3< 3:=Nat.mod_lt _ (by decide)
    have E:L%3=0∨L%3=1∨L%3=2:=by omega
    rcases E with E|E|E
    · have h:L=3*m:=by omega
      have T:=MathProofs.CorrelationGapBlockMinimumGrid.R0.residue_minimum m hm
      rw [h] at H ⊢
      have Q:(3*m)/3=m:=by omega
      simp [sharpMinValue,Q,show m ≠ 0 by omega,show 3*m%3=0 by omega,show 3*m≠ 1 by omega,show 3*m≠ 2 by omega,show 3*m≠ 3 by omega,show 3*m≠ 4 by omega,show 3*m≠ 5 by omega]
      push_cast;simpa using T
    · have h:L=3*m+1:=by omega
      have T:=MathProofs.CorrelationGapBlockMinimumGrid.R1.residue_minimum m hm
      rw [h] at H ⊢
      have Q:(3*m+1)/3=m:=by omega
      simp [sharpMinValue,Q,show m ≠ 0 by omega,show (3*m+1)%3=1 by omega,show 3*m+1≠ 1 by omega,show 3*m+1≠ 2 by omega,show 3*m+1≠ 3 by omega,show 3*m+1≠ 4 by omega,show 3*m+1≠ 5 by omega]
      push_cast;exact T
    · have h:L=3*m+2:=by omega
      have T:=MathProofs.CorrelationGapBlockMinimumGrid.R2.residue_minimum m hm
      rw [h] at H ⊢
      have Q:(3*m+2)/3=m:=by omega
      simp [sharpMinValue,Q,show m ≠ 0 by omega,show (3*m+2)%3=2 by omega,show 3*m+2≠ 1 by omega,show 3*m+2≠ 2 by omega,show 3*m+2≠ 3 by omega,show 3*m+2≠ 4 by omega,show 3*m+2≠ 5 by omega]
      push_cast;exact T
#print axioms all_sizes_minimum
end
end MathProofs.CorrelationGapBlockGridReduction
