import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockCountUniqueness
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def panelGrid {L:ℕ}(counts:Fin 4→Fin 3→ℕ)(hc:∀v i,counts v i≤L)(v:Fin 4):SortedGrid L:=
  tripleToGrid (sortedAtom counts v)
    (sort_triple_le (hc v 0) (hc v 1) (hc v 2))
    (sorted_triple (counts v 0) (counts v 1) (counts v 2))
theorem panelGrid_triple {L:ℕ}(counts:Fin 4→Fin 3→ℕ)(hc:∀v i,counts v i≤L)(v:Fin 4):
    toTriple (panelGrid counts hc v)=sortedAtom counts v:=rfl
theorem panelGrid_matrix {L:ℕ}(counts:Fin 4→Fin 3→ℕ)(hc:∀v i,counts v i≤L):
    gridMatrix (panelGrid counts hc)=featureMatrix counts:=by
  funext v
  rw [sortedAtom_row]
  simp [gridMatrix,gridFeature,panelGrid_triple]
theorem panelGrid_inj {L:ℕ}(counts:Fin 4→Fin 3→ℕ)(hc:∀v i,counts v i≤L)(hd:(featureMatrix counts).det≠0):
    Function.Injective (panelGrid counts hc):=by
  intro i j E;exact sortedAtom_injective counts hd (congrArg toTriple E)
theorem panelGrid_zero {L:ℕ}{z:Coeff}(counts:Fin 4→Fin 3→ℕ)(hc:∀v i,counts v i≤L)
    (hz:∀v,z.R (counts v 0) (counts v 1) (counts v 2)=0)(v:Fin 4):
    gridCost z (panelGrid counts hc v)=0:=by
  unfold gridCost
  rw [panelGrid_triple]
  unfold sortedAtom
  rw [sort_triple_poly,hz,zero_div]

theorem signed_norm_from_poly {L:ℕ}(c:Fin 4→SortedGrid L)(v:SortedGrid L)
    (A:Fin 4→Fin 4→ZP)(b:Fin 4→ZP)(σ:Fin 4→Bool)(n:ℝ)(hn:0≤n)
    (HA:evalMat A n=gridMatrix c)(Hb:(fun k=>evaluate (b k) n)=gridFeature v)
    (HS:∀i,nonneg (scale (pSign (σ i)) (pCramer A b i))=true):
    evaluate (pNormNum A b σ) n=gridNormNumerator c v:=by
  rw [eval_pNormNum,HA,Hb]
  unfold gridNormNumerator
  congr 1
  apply sum_congr rfl
  intro i _
  have E:=evaluate_nonneg _ n hn (HS i)
  rw [eval_scale,eval_sign,eval_pCramer,HA,Hb] at E
  change signReal (σ i)*gridNumerator c v i=|gridNumerator c v i|
  cases h:σ i
  · have K:gridNumerator c v i≤0:=by simpa [signReal,h,gridNumerator] using E
    simp [signReal,h,abs_of_nonpos K]
  · have K:0≤gridNumerator c v i:=by simpa [signReal,h,gridNumerator] using E
    simp [signReal,h,abs_of_nonneg K]

theorem ratio_from_signed_comparison {L:ℕ}(z:Coeff)(c:Fin 4→SortedGrid L)(v:SortedGrid L)
    (p:PCoeff)(A:Fin 4→Fin 4→ZP)(B Pstar:ZP)(n:ℝ)
    (Hz:evalCoeff p n=z)(HA:evalMat A n=gridMatrix c)
    (HB:evaluate B n=gridNormNumerator c v)(HP:evaluate Pstar n=gridResidual z v)
    (vp:0<gridResidual z v)
    (H:∀σ:Fin 4→Bool,∀x:SortedGrid L,(∀i,x≠c i)→
        0≤(evalCoeff (pComparison p A B Pstar σ) n).R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2):
    ∀x,(∀i,x≠c i)→gridResidual z v*gridNormNumerator c x≤gridNormNumerator c v*gridResidual z x:=by
  intro x hx
  have E:∀σ:Fin 4→Bool,gridResidual z v*((gridMatrix c).det+∑i,signReal (σ i)*gridNumerator c x i)
      ≤gridNormNumerator c v*gridResidual z x:=by
    intro σ
    have Q:=H σ x hx
    rw [eval_pComparison, Hz, HA, HB, HP] at Q
    change 0 ≤ gridNormNumerator c v*gridResidual z x-gridResidual z v*((gridMatrix c).det+∑i,signReal (σ i)*gridNumerator c x i) at Q
    linarith
  have K:∀σ:Fin 4→Bool,∑i,signReal (σ i)*gridNumerator c x i≤
      gridNormNumerator c v*gridResidual z x/gridResidual z v-(gridMatrix c).det:=by
    intro σ
    have V:=(E σ)
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ vp).mpr
    nlinarith only [V]
  have Q:=signed_sum_bound _ _ K
  have Q':gridNormNumerator c x≤gridNormNumerator c v*gridResidual z x/gridResidual z v:=by unfold gridNormNumerator at ⊢; unfold gridNormNumerator at Q; linarith only [Q]
  nlinarith only [(le_div_iff₀ vp).mp Q']

theorem maskSign_surj : Function.Surjective (fun (u:Fin 16)(i:Fin 4)=>Nat.testBit u.val i.val):=by decide
#print axioms ratio_from_signed_comparison
#print axioms panelGrid_matrix
theorem basis_attained_optimal {L:ℕ}(hL:1<L)(z:Coeff)(he:0<z.e)
    (opt:threeOpt L=exactGridValue L z)(c:Fin 4→SortedGrid L)(w:Fin 4→ℝ)
    (wn:∀i,0≤w i)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (Z:∀i,gridCost z (c i)=0):
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧
      expect q coverage=threeOpt L∧gridProb q=basisMass c w:=by
  have P:GridMoments (basisMass c w):=by
    intro i
    rw [basisMass_weighted_sum]
    exact congrFun W i
  have N:∀x,0≤basisMass c w x:=by
    intro x;unfold basisMass
    exact sum_nonneg (fun i _=>mul_nonneg (wn i) (by unfold pointMass;split_ifs <;> norm_num))
  obtain ⟨q,hq,E⟩:=gridMoments_realize hL (basisMass c w) N P
  have G:=gridCost_gap (by omega:0<L) z he q hq
  rw [E,basisMass_weighted_sum] at G
  simp [Z] at G
  exact ⟨q,hq,by linarith only [opt,G],E⟩
#print axioms basis_attained_optimal
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
