import MathProofs.CorrelationGapBlockGridMatrix
import MathProofs.CorrelationGapBlockZeroReduction
import MathProofs.CorrelationGapBlockZeroSupport
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlockThreeSharp
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def sortTriple (a b c:ℕ):Triple:=
  if a ≤ b then
    if b ≤ c then (a,b,c) else if a ≤ c then (a,c,b) else (c,a,b)
  else
    if a ≤ c then (b,a,c) else if b ≤ c then (b,c,a) else (c,b,a)
def tripleCounts (x:Triple):Fin 3→ℕ:=![x.1,x.2.1,x.2.2]
def tripleS (x:Triple):ℝ:=(x.1:ℝ)+x.2.1+x.2.2
def tripleD (x:Triple):ℝ:=(x.1:ℝ)^2+(x.2.1:ℝ)^2+(x.2.2:ℝ)^2
def tripleC (x:Triple):ℝ:=(x.1:ℝ)*x.2.1+(x.2.1:ℝ)*x.2.2+(x.2.2:ℝ)*x.1
def tripleH (x:Triple):ℝ:=(x.1:ℝ)*x.2.1*x.2.2
theorem sorted_triple (a b c:ℕ):(sortTriple a b c).1≤(sortTriple a b c).2.1 ∧ (sortTriple a b c).2.1≤(sortTriple a b c).2.2:=by
  unfold sortTriple;split_ifs <;> simp_all <;> omega
theorem sort_triple_le {L a b c:ℕ}(A:a ≤ L)(B:b ≤ L)(C:c ≤ L):
    (sortTriple a b c).1≤L ∧ (sortTriple a b c).2.1≤L ∧ (sortTriple a b c).2.2≤L:=by
  unfold sortTriple;split_ifs <;> simp_all
theorem sort_triple_eq {a b c:ℕ}(A:a ≤ b)(B:b ≤ c):sortTriple a b c=(a,b,c):=by simp [sortTriple,A,B]
theorem sort_triple_S (a b c:ℕ):tripleS (sortTriple a b c)=tripleS (a,b,c):=by
  unfold sortTriple;split_ifs <;> simp [tripleS] <;> ring
theorem sort_triple_D (a b c:ℕ):tripleD (sortTriple a b c)=tripleD (a,b,c):=by
  unfold sortTriple;split_ifs <;> simp [tripleD] <;> ring
theorem sort_triple_C (a b c:ℕ):tripleC (sortTriple a b c)=tripleC (a,b,c):=by
  unfold sortTriple;split_ifs <;> simp [tripleC] <;> ring
theorem sort_triple_H (a b c:ℕ):tripleH (sortTriple a b c)=tripleH (a,b,c):=by
  unfold sortTriple;split_ifs <;> simp [tripleH] <;> ring <;> simp
theorem sort_triple_poly (z:Coeff)(a b c:ℕ):
    z.R (sortTriple a b c).1 (sortTriple a b c).2.1 (sortTriple a b c).2.2=z.R a b c:=by
  unfold sortTriple;split_ifs <;> simp [Coeff.R,poly] <;> ring
theorem sort_triple_perm (a b c:ℕ)(v:Triple):
    sortTriple a b c=v→
    (v=(a,b,c)∨v=(a,c,b)∨v=(b,a,c)∨v=(b,c,a)∨v=(c,a,b)∨v=(c,b,a)):=by
  unfold sortTriple;split_ifs <;> intro H <;> subst v <;> tauto

def sortedBlockCounts {L:ℕ}(S:Bundle (Ground 3 L)):Triple:=
  sortTriple (blockCount S 0) (blockCount S 1) (blockCount S 2)
def countTypeMass {L:ℕ}(q:Law (Ground 3 L))(x:Triple):ℝ:=
  ∑ S:Bundle (Ground 3 L),if sortedBlockCounts S=x then q S else 0
theorem countTypeMass_nonneg {L:ℕ}{q:Law (Ground 3 L)}(hq:IsPI q (fun _=>1/3))(x:Triple):
    0≤countTypeMass q x:=by
  unfold countTypeMass;apply sum_nonneg;intro S _;split_ifs <;> simp [hq.nonneg S]
theorem sortedCounts_zero {L:ℕ}(hL:0 < L)(z:Coeff)(q:Law (Ground 3 L))
    (hq:IsPI q (fun _=>1/3))(he:0 < z.e)
    (H:GridNonneg L z.a z.b z.c z.d z.e)
    (E:expect q coverage=exactGridValue L z)
    (S:Bundle (Ground 3 L))(hS:0 < q S):
    ZeroAt L z.a z.b z.c z.d z.e (sortedBlockCounts S).1 (sortedBlockCounts S).2.1 (sortedBlockCounts S).2.2:=by
  have T:=optimum_supported_on_dual_zeros hL z q hq he H E S hS
  have B:=sort_triple_le (blockCount_le S 0) (blockCount_le S 1) (blockCount_le S 2)
  refine ⟨B.1,B.2.1,B.2.2,?_⟩
  change z.R (sortedBlockCounts S).1 (sortedBlockCounts S).2.1 (sortedBlockCounts S).2.2=0
  unfold sortedBlockCounts
  rw [sort_triple_poly]
  exact T
#print axioms sortedCounts_zero
theorem sorted_raw_moments {L:ℕ}(hL:0 < L)(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    expect q (fun S=>tripleS (sortedBlockCounts S))=L ∧
    expect q (fun S=>tripleD (sortedBlockCounts S))=((L:ℝ)^2+2*L)/3 ∧
    expect q (fun S=>tripleC (sortedBlockCounts S))=(L:ℝ)^2/3 :=by
  constructor
  · have A:=rawResidual_expect hL (⟨0,1,0,0,0⟩:Coeff) q hq
    simp only [sortedBlockCounts,sort_triple_S]
    simpa [tripleS,rawVec,Coeff.R,poly] using A
  · constructor
    · have A:=rawResidual_expect hL (⟨0,0,1,0,0⟩:Coeff) q hq
      simp only [sortedBlockCounts,sort_triple_D]
      simpa [tripleD,rawVec,Coeff.R,poly] using A
    · have A:=rawResidual_expect hL (⟨0,0,0,1,0⟩:Coeff) q hq
      simp only [sortedBlockCounts,sort_triple_C]
      simpa [tripleC,rawVec,Coeff.R,poly] using A
theorem countTypeMass_regroup {L n:ℕ}(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    (vs:Fin n→Triple)(inj:Function.Injective vs)
    (support:∀S:Bundle (Ground 3 L),0 < q S→∃v,sortedBlockCounts S=vs v)
    (f:Triple→ℝ):
    ∑ v,countTypeMass q (vs v)*f (vs v)=expect q (fun S=>f (sortedBlockCounts S)):=by
  unfold countTypeMass expect
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases Z:q S=0
  · simp [Z]
  · obtain ⟨v,V⟩:=support S (lt_of_le_of_ne (hq.nonneg S) (Ne.symm Z))
    rw [Finset.sum_eq_single v]
    · simp [V]
    · intro u _ hu
      have N:sortedBlockCounts S≠vs u:=by
        intro X
        exact hu (inj (X.symm.trans V))
      simp [N]
    · simp
theorem countTypeMass_moments {L n:ℕ}(hL:0 < L)(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    (vs:Fin n→Triple)(inj:Function.Injective vs)
    (support:∀S:Bundle (Ground 3 L),0 < q S→∃v,sortedBlockCounts S=vs v):
    (∑v,countTypeMass q (vs v))=1 ∧
    (∑v,countTypeMass q (vs v)*tripleS (vs v))=L ∧
    (∑v,countTypeMass q (vs v)*tripleD (vs v))=((L:ℝ)^2+2*L)/3 ∧
    (∑v,countTypeMass q (vs v)*tripleC (vs v))=(L:ℝ)^2/3:=by
  have E:=sorted_raw_moments hL q hq
  have A:=countTypeMass_regroup q hq vs inj support (fun _=>1)
  have B:=countTypeMass_regroup q hq vs inj support tripleS
  have C:=countTypeMass_regroup q hq vs inj support tripleD
  have D:=countTypeMass_regroup q hq vs inj support tripleC
  refine ⟨?_,B.trans E.1,C.trans E.2.1,D.trans E.2.2⟩
  simpa [expect,hq.mass] using A
#print axioms sorted_raw_moments
#print axioms countTypeMass_moments
end
end MathProofs.CorrelationGapBlockGridReduction
