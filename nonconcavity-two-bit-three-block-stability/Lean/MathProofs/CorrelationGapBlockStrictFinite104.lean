import MathProofs.CorrelationGapBlockStabilityFinite104
import MathProofs.CorrelationGapBlockStrictRatio
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite104
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def extRoots:List Triple:=win::roots
def winP:PT:=(const (win.1:ℤ),const (win.2.1:ℤ),const (win.2.2:ℤ))
def extPRoots:List PT:=winP::pRoots
theorem ext_root_lists_eval:
    (∀y∈extPRoots,∃a∈extRoots,evalPT y 0=castTriple a)∧
    (∀a∈extRoots,∃y∈extPRoots,evalPT y 0=castTriple a)∧
    (∀a∈extRoots,a.1≤a.2.1∧a.2.1≤a.2.2):=by
  exact prepend_root_lists_eval 0 winP win pRoots roots
    (by norm_num [winP,evalPT,castTriple,eval_const,win]) (by decide) root_lists_eval
theorem strict_checks (u:Fin 16):let Q:=shiftCoeff (explicitQ u);
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 104
    (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) extRoots ∧
    pNeighborCheck Q (const 104) extPRoots=true:=by
  fin_cases u <;> decide
theorem strict_signed_grid (u:Fin 16)(x:SortedGrid 104)(out:∀i,x≠c i)(hv:x≠vstar):
    0≤(evalCoeff (shiftCoeff (pComparison ppCoeff AP Bpoly Pstar (maskSign u))) 0).R
       (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:=by
  rw [explicitQ_eq]
  have hF:¬forbiddenTypes extRoots (toTriple x):=by
    intro N
    unfold forbiddenTypes sortOfTriple at N
    rw [sort_triple_eq (toTriple_sorted x).1 (toTriple_sorted x).2] at N
    rcases List.mem_cons.mp N with E|N
    · apply hv;apply toTriple_injective;exact E
    · obtain ⟨i,E⟩:=List.mem_ofFn.mp N
      apply out i
      apply toTriple_injective
      rw [c_triple]
      exact E.symm
  have H:=strict_checks u
  exact finitePoly_grid H.1 H.2.1 H.2.2 ext_root_lists_eval.1 ext_root_lists_eval.2.1 ext_root_lists_eval.2.2
    _ _ _ (toTriple_le x).1 (toTriple_le x).2.1 (toTriple_le x).2.2 hF
theorem strict_ratio:
    ∀x:SortedGrid 104,(∀i,x≠c i)→x≠vstar→
      1≤gridNormNumerator c vstar*gridResidual coeff x-gridResidual coeff vstar*gridNormNumerator c x:=by
  apply strict_ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  intro σ x hx hv
  obtain ⟨u,rfl⟩:=maskSign_surj σ
  exact strict_signed_grid u x hx hv
#print axioms strict_ratio
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite104
