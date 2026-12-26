import MathProofs.CorrelationGapBlockPolynomialNeighbors
import MathProofs.CorrelationGapBlockCertificateBridge
import MathProofs.CorrelationGapBlockSharpTVEquality
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def shiftCoeff (p:PCoeff):PCoeff:=⟨sub p.a (const 1),p.b,p.c,p.d,p.e⟩
theorem eval_shiftCoeff (p:PCoeff)(n i j k:ℝ):
    (evalCoeff (shiftCoeff p) n).R i j k=(evalCoeff p n).R i j k-1:=by
  simp [shiftCoeff,evalCoeff,Coeff.R,poly,eval_sub,eval_const]
  ring

theorem strict_ratio_from_signed_comparison {L:ℕ}(z:Coeff)(c:Fin 4→SortedGrid L)(v:SortedGrid L)
    (p:PCoeff)(A:Fin 4→Fin 4→ZP)(B Pstar:ZP)(n:ℝ)
    (Hz:evalCoeff p n=z)(HA:evalMat A n=gridMatrix c)
    (HB:evaluate B n=gridNormNumerator c v)(HP:evaluate Pstar n=gridResidual z v)
    (H:∀σ:Fin 4→Bool,∀x:SortedGrid L,(∀i,x≠c i)→x≠v→
        0≤(evalCoeff (shiftCoeff (pComparison p A B Pstar σ)) n).R
          (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2):
    ∀x,(∀i,x≠c i)→x≠v→
      1≤gridNormNumerator c v*gridResidual z x-gridResidual z v*gridNormNumerator c x:=by
  classical
  intro x hx hv
  let σ:Fin 4→Bool:=fun i=>decide (0≤gridNumerator c x i)
  have E:∀i,signReal (σ i)*gridNumerator c x i=|gridNumerator c x i|:=by
    intro i
    by_cases h:0≤gridNumerator c x i
    · simp [signReal,σ,h,abs_of_nonneg h]
    · simp [signReal,σ,h,abs_of_neg (lt_of_not_ge h)]
  have Q:=H σ x hx hv
  rw [eval_shiftCoeff,eval_pComparison, Hz, HA, HB, HP] at Q
  change 0 ≤ gridNormNumerator c v*gridResidual z x-gridResidual z v*((gridMatrix c).det+∑i,signReal (σ i)*gridNumerator c x i)-1 at Q
  simp only [E] at Q
  unfold gridNormNumerator at ⊢
  -- The left norm at v must remain identical when unfolding.
  unfold gridNormNumerator at Q
  linarith only [Q]
#print axioms strict_ratio_from_signed_comparison

theorem cramer_equality_support {L:ℕ}(hL:1<L)(z:Coeff)(he:0<z.e)
    (opt:threeOpt L=exactGridValue L z)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:0<(gridMatrix c).det)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (Z:∀i,gridCost z (c i)=0)
    (v:SortedGrid L)(vp:0<gridResidual z v)
    (B:∀x,(∀i,x≠c i)→gridResidual z v*gridNormNumerator c x≤gridNormNumerator c v*gridResidual z x)
    (strictB:∀x,(∀i,x≠c i)→x≠v→
        1≤gridNormNumerator c v*gridResidual z x-gridResidual z v*gridNormNumerator c x)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
    tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage)→
      ∀x,(∀i,x≠c i)→x≠v→gridProb q x=0:=by
  let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
  have Lp:0<(L:ℝ):=by exact_mod_cast (show 0<L from by omega)
  have cancelCost (x:SortedGrid L):K*gridCost z x=
      gridNormNumerator c v*gridResidual z x/(2*(gridMatrix c).det*gridResidual z v):=by
    unfold K
    change (z.e*(L:ℝ)^3)*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)*
        (gridResidual z x/(z.e*(L:ℝ)^3))=_
    field_simp [he.ne',Lp.ne',hdet.ne',vp.ne'] <;> ring
  have C:∀x,(∀i,x≠c i)→(1+∑i,|gridCoordinate c x i|)/2≤K*gridCost z x:=by
    intro x hx
    have H:=B x hx
    rw [gridNormNumerator_eq c hdet x] at H
    rw [cancelCost]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [H]
  have C':∀x,(∀i,x≠c i)→x≠v→(1+∑i,|gridCoordinate c x i|)/2<K*gridCost z x:=by
    intro x hx hv
    have H:=strictB x hx hv
    rw [gridNormNumerator_eq c hdet x] at H
    rw [cancelCost]
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith only [H]
  have M:∀i,w i=∑x,gridProb q x*gridCoordinate c x i:=
    (grid_coordinate_moment_relation c hdet.ne' (gridProb q) w W).mp
       (gridProb_has_moments (by omega:0<L) q hq)
  change tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage)→∀x:SortedGrid L,(∀i,x≠c i)→x≠v→gridProb q x=0
  intro Eq x hx hv
  change tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage) at Eq
  rw [opt,←gridCost_gap (by omega:0<L) z he q hq] at Eq
  have H:=gridProb_nonneg q hq x
  by_contra hn
  have Hp:0<gridProb q x:=lt_of_le_of_ne H (Ne.symm hn)
  have E:=equality_support c inj (gridCoordinate c) (gridProb q) w (gridCost z) K M
    (gridProb_nonneg q hq) (gridCoordinate_basis c hdet.ne') Z C Eq x Hp hx
  exact (ne_of_lt (C' x hx hv)) E
#print axioms cramer_equality_support
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
theorem prepend_root_lists_eval (n:ℝ)(p:PT)(v:Triple)(pr:List PT)(roots:List Triple)
    (P:evalPT p n=castTriple v)(V:v.1≤v.2.1∧v.2.1≤v.2.2)
    (H:(∀y∈pr,∃a∈roots,evalPT y n=castTriple a)∧
      (∀a∈roots,∃y∈pr,evalPT y n=castTriple a)∧
      (∀a∈roots,a.1≤a.2.1∧a.2.1≤a.2.2)):
    (∀y∈p::pr,∃a∈v::roots,evalPT y n=castTriple a)∧
      (∀a∈v::roots,∃y∈p::pr,evalPT y n=castTriple a)∧
      (∀a∈v::roots,a.1≤a.2.1∧a.2.1≤a.2.2):=by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨v,List.mem_cons_self,P⟩
    · obtain ⟨a,ha,E⟩:=H.1 y hy
      exact ⟨a,List.mem_cons_of_mem _ ha,E⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨p,List.mem_cons_self,P⟩
    · obtain ⟨y,hy,E⟩:=H.2.1 a ha
      exact ⟨y,List.mem_cons_of_mem _ hy,E⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact V
    · exact H.2.2 a ha
#print axioms prepend_root_lists_eval
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
