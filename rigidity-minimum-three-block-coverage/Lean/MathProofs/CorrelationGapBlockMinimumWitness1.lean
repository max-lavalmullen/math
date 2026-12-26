import MathProofs.CorrelationGapBlockMinimumResidue1
import MathProofs.CorrelationGapBlockMinimumBridge
namespace MathProofs.CorrelationGapBlockMinimumGrid
namespace R1
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def massden (m:ℝ):ℝ:=9*(2*m + 1)*(3*m - 1)
def massnum (m:ℝ):Fin 4→ℝ:=![3*m + 1,3*(3*m - 1),4*(3*m - 1)*(3*m + 1),3*(2*m - 1)*(3*m + 1)]
def weight (m:ℝ)(i:Fin 4):ℝ:=massnum m i/massden m
theorem massden_pos (m:ℝ)(hm:2≤ m):0< massden m:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:massden m=54*u^2 + 225*u + 225:=by unfold massden;dsimp [u];ring
  rw [E] <;> positivity
theorem massnum_nonneg (m:ℝ)(hm:2≤ m)(i:Fin 4):0≤ massnum m i:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  fin_cases i
  · change 0 ≤ massnum m 0
    have E:massnum m 0=3*u + 7:=by simp [massnum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0 ≤ massnum m 1
    have E:massnum m 1=9*u + 15:=by simp [massnum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0 ≤ massnum m 2
    have E:massnum m 2=36*u^2 + 144*u + 140:=by simp [massnum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
  · change 0 ≤ massnum m 3
    have E:massnum m 3=18*u^2 + 69*u + 63:=by simp [massnum] <;> dsimp [u] <;> ring
    rw [E] <;> positivity
theorem weight_nonneg (m:ℝ)(hm:2≤ m)(i:Fin 4):0≤ weight m i:=
  div_nonneg (massnum_nonneg m hm i) (massden_pos m hm).le
def roots (m:ℕ):Fin 4→Triple:=![(0,3*m,3*m),(0,3*m + 1,3*m + 1),(m,m,m),(m,m,m + 1)]
def point (m:ℕ)(hm:2≤ m)(i:Fin 4):SortedGrid (3*m+1):=tripleToGrid (roots m i)
  (by fin_cases i <;> simp [roots] <;> omega)
  (by fin_cases i <;> simp [roots] <;> omega)
def z (m:ℝ):Coeff:=⟨a m,b m,c m,d m,1⟩
theorem contact_zero (m:ℕ)(hm:2≤ m)(i:Fin 4):
    (z m).R (toTriple (point m hm i)).1 (toTriple (point m hm i)).2.1 (toTriple (point m hm i)).2.2=0:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have hn:den m≠ 0:=(den_pos m M).ne'
  have mh:1≤ m:=by omega
  fin_cases i <;> simp [z,Coeff.R,poly,point,toTriple_tripleToGrid,roots,a,b,c,d, Nat.cast_sub mh]
  all_goals push_cast;field_simp [hn];simp only [den,an,bn,cn,dn];ring
theorem moments (m:ℕ)(hm:2≤ m):GridMoments (basisMass (point m hm) (weight m)):=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have hn:massden m≠ 0:=(massden_pos m M).ne'
  have mh:1≤ m:=by omega
  intro j
  rw [basisMass_weighted_sum]
  fin_cases j <;> simp [gridFeature,momentVector,point,roots,toTriple_tripleToGrid,weight,massnum,
    tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero, Nat.cast_sub mh]
  all_goals push_cast;field_simp [hn];unfold massden;ring
theorem residue_minimum (m:ℕ)(hm:2≤ m):SharpMinimumCoverage (3*m+1) (2/3+((m:ℝ)^2*(3*(m:ℝ) + 1)*(18*(m:ℝ)^2 - (m:ℝ) - 3)/(9*(2*(m:ℝ) + 1)*(3*(m:ℝ) - 1)))/((3*(m:ℝ)+1)^3)):=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have hn:den m≠ 0:=(den_pos m M).ne'
  have HL:0< 3*(m:ℝ)+1:=by linarith
  have H:=sharp_minimum_from_grid (3*m+1) (by omega) (z m) (by norm_num [z]) (point m hm) (weight m)
    (weight_nonneg m M) (moments m hm) (by
      intro x
      have S:=toTriple_sorted x;have B:=toTriple_le x
      have T:=all_grid m (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2 hm S.1 S.2 B.2.2
      unfold residual at T
      unfold z Coeff.R poly
      linarith only [T]) (contact_zero m hm)
  have E:exactGridValue (3*m+1) (z m)=2/3+((m:ℝ)^2*(3*(m:ℝ) + 1)*(18*(m:ℝ)^2 - (m:ℝ) - 3)/(9*(2*(m:ℝ) + 1)*(3*(m:ℝ) - 1)))/((3*(m:ℝ)+1)^3):=by
    unfold exactGridValue z a b c d
    push_cast
    have H1:0< 2*(m:ℝ)-1:=by linarith
    have H2:0< 2*(m:ℝ)+1:=by linarith
    have H3:0< 3*(m:ℝ)-1:=by linarith
    have H4:0< 3*(m:ℝ)+1:=by linarith
    have H5:0< 9*(m:ℝ)+4:=by linarith
    field_simp [hn,HL.ne',H1.ne',H2.ne',H3.ne',H4.ne',H5.ne']
    unfold den an bn cn dn;ring
  rwa [←E]
#print axioms residue_minimum
end
end R1
end MathProofs.CorrelationGapBlockMinimumGrid
