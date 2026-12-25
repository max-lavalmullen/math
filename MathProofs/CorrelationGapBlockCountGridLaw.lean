import MathProofs.CorrelationGapBlockGenericPanel
import MathProofs.CorrelationGapBlockSharpTV
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

abbrev GridType (L:ℕ):=Fin (L + 1)×Fin (L + 1)×Fin (L + 1)
def GridOrdered {L:ℕ}(x:GridType L):Prop:=x.1.val ≤ x.2.1.val∧x.2.1.val ≤ x.2.2.val
abbrev SortedGrid (L:ℕ):={x:GridType L//GridOrdered x}
instance (L:ℕ):Fintype (SortedGrid L):=Fintype.ofFinite _
def toTriple {L:ℕ}(x:SortedGrid L):Triple:=(x.val.1.val,x.val.2.1.val,x.val.2.2.val)
theorem toTriple_injective (L:ℕ):Function.Injective (@toTriple L):=by
  intro x y E
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst E)
  · apply Prod.ext
    · exact Fin.ext (congrArg (fun t:Triple=>t.2.1) E)
    · exact Fin.ext (congrArg (fun t:Triple=>t.2.2) E)
theorem toTriple_sorted {L:ℕ}(x:SortedGrid L):(toTriple x).1 ≤ (toTriple x).2.1∧(toTriple x).2.1 ≤ (toTriple x).2.2:=x.prop
theorem toTriple_le {L:ℕ}(x:SortedGrid L):(toTriple x).1 ≤ L∧(toTriple x).2.1 ≤ L∧(toTriple x).2.2 ≤ L:=by
  change x.val.1.val ≤ L ∧ x.val.2.1.val ≤ L ∧ x.val.2.2.val ≤ L
  exact ⟨by have H:=x.val.1.isLt;omega,by have H:=x.val.2.1.isLt;omega,by have H:=x.val.2.2.isLt;omega⟩
def tripleToGrid {L:ℕ}(x:Triple)(h:x.1 ≤ L∧x.2.1 ≤ L∧x.2.2 ≤ L)(s:x.1 ≤ x.2.1∧x.2.1 ≤ x.2.2):SortedGrid L:=
  ⟨(⟨x.1,by omega⟩,⟨x.2.1,by omega⟩,⟨x.2.2,by omega⟩),s⟩
theorem toTriple_tripleToGrid {L:ℕ}(x:Triple)(h:x.1 ≤ L∧x.2.1 ≤ L∧x.2.2 ≤ L)(s:x.1 ≤ x.2.1∧x.2.1 ≤ x.2.2):
    toTriple (tripleToGrid x h s)=x:=rfl

def bundleGrid {L:ℕ}(S:Bundle (Ground 3 L)):SortedGrid L:=
  tripleToGrid (sortedBlockCounts S)
    (sort_triple_le (blockCount_le S 0) (blockCount_le S 1) (blockCount_le S 2))
    (sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2))
theorem toTriple_bundleGrid {L:ℕ}(S:Bundle (Ground 3 L)):toTriple (bundleGrid S)=sortedBlockCounts S:=rfl
def gridProb {L:ℕ}(q:Law (Ground 3 L))(x:SortedGrid L):ℝ:=countTypeMass q (toTriple x)
theorem gridProb_nonneg {L:ℕ}(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))(x:SortedGrid L):
    0 ≤ gridProb q x:=countTypeMass_nonneg hq _
theorem gridProb_regroup {L:ℕ}(q:Law (Ground 3 L))(f:Triple→ℝ):
    ∑x:SortedGrid L,gridProb q x*f (toTriple x)=expect q (fun S=>f (sortedBlockCounts S)):=by
  unfold gridProb countTypeMass expect
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_single (bundleGrid S)]
  · simp [toTriple_bundleGrid]
  · intro x _ hx
    have N:sortedBlockCounts S ≠ toTriple x:=by
      intro E
      exact hx ((toTriple_injective L) (E.symm.trans (toTriple_bundleGrid S).symm))
    simp [N]
  · simp
theorem gridProb_moments {L:ℕ}(hL:0 < L)(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    (∑x,gridProb q x)=1∧
    (∑x,gridProb q x*tripleS (toTriple x))=L∧
    (∑x,gridProb q x*tripleD (toTriple x))=((L:ℝ)^2 + 2*L)/3∧
    (∑x,gridProb q x*tripleC (toTriple x))=(L:ℝ)^2/3:=by
  have E:=sorted_raw_moments hL q hq
  have A:=gridProb_regroup q (fun _=>1)
  have B:=gridProb_regroup q tripleS
  have C:=gridProb_regroup q tripleD
  have D:=gridProb_regroup q tripleC
  refine ⟨?_,B.trans E.1,C.trans E.2.1,D.trans E.2.2⟩
  simpa [expect,hq.mass] using A

def gridCounts {L:ℕ}(x:SortedGrid L):Fin 3→ℕ:=tripleCounts (toTriple x)
theorem gridCounts_le {L:ℕ}(x:SortedGrid L)(i:Fin 3):gridCounts x i ≤ L:=by
  have E:=toTriple_le x
  fin_cases i <;> simp [gridCounts,tripleCounts] <;> tauto
theorem gridCounts_S {L:ℕ}(x:SortedGrid L):sum3 (Panel.countRaw gridCounts x)=tripleS (toTriple x):=by
  simp [sum3,Panel.countRaw,gridCounts,tripleCounts,tripleS]
theorem gridCounts_D {L:ℕ}(x:SortedGrid L):sq3 (Panel.countRaw gridCounts x)=tripleD (toTriple x):=by
  simp [sq3,Panel.countRaw,gridCounts,tripleCounts,tripleD]
theorem gridCounts_C {L:ℕ}(x:SortedGrid L):cross3 (Panel.countRaw gridCounts x)=tripleC (toTriple x):=by
  simp [cross3,Panel.countRaw,gridCounts,tripleCounts,tripleC]
theorem gridLaw_realizable {L:ℕ}(hL:1 < L)(p:SortedGrid L→ℝ)(hn:∀x,0 ≤ p x)
    (hm:∑x,p x = 1)
    (hS:∑x,p x*tripleS (toTriple x)=L)
    (hD:∑x,p x*tripleD (toTriple x)=((L:ℝ)^2 + 2*L)/3)
    (hC:∑x,p x*tripleC (toTriple x)=(L:ℝ)^2/3):
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧gridProb q = p:=by
  have H:Panel.RawMassCert L (@gridCounts L) p 1:=by
    refine ⟨hL,gridCounts_le,hn,by norm_num,hm,?_,?_,?_⟩
    · simpa [gridCounts_S] using hS
    · simpa [gridCounts_D] using hD
    · simpa [gridCounts_C] using hC
  let q:=Panel.countOrbitLaw (L:=L) gridCounts p
  have Q:=Panel.normalized_mass_PI H
  have Q':IsPI q (fun _=>1/3):=by simpa [q] using Q
  refine ⟨q,Q',?_⟩
  funext x
  unfold gridProb q
  rw [Panel.countOrbit_typeMass (by omega:0 < L) gridCounts gridCounts_le p]
  have E:∀v:SortedGrid L,sortTriple (gridCounts v 0) (gridCounts v 1) (gridCounts v 2)=toTriple v:=by
    intro v
    unfold gridCounts tripleCounts
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    exact sort_triple_eq (toTriple_sorted v).1 (toTriple_sorted v).2
  simp_rw [E,(toTriple_injective L).eq_iff]
  simp
def gridCost {L:ℕ}(z:Coeff)(x:SortedGrid L):ℝ:=
  z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2/(z.e*(L:ℝ)^3)
theorem gridCost_gap {L:ℕ}(hL:0 < L)(z:Coeff)(he:0 < z.e)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    ∑x,gridProb q x*gridCost z x = exactGridValue L z - expect q coverage:=by
  unfold gridCost
  have M:=gridProb_regroup q (fun t=>z.R t.1 t.2.1 t.2.2)
  have E:expect q (fun S=>z.R (sortedBlockCounts S).1 (sortedBlockCounts S).2.1 (sortedBlockCounts S).2.2)=
      expect q (fun S=>z.R (rawVec S 0) (rawVec S 1) (rawVec S 2)):=by
    congr 1;funext S;unfold sortedBlockCounts;rw [sort_triple_poly];rfl
  rw [E,rawResidual_expect hL z q hq] at M
  simp_rw [←mul_div_assoc]
  rw [←sum_div,M]
  unfold exactGridValue
  have P:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  field_simp [P,he.ne'] <;> ring
#print axioms gridProb_moments
#print axioms gridLaw_realizable
#print axioms gridCost_gap
end
end MathProofs.CorrelationGapBlockGridReduction
