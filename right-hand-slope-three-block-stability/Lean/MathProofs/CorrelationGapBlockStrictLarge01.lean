import MathProofs.CorrelationGapBlockStabilityLarge01
import MathProofs.CorrelationGapBlockExtendedPolynomial
import MathProofs.CorrelationGapBlockStrictRatio
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability01
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def extRoots (n:ℕ):List Triple:=win n::roots n
def extPRoots:List PT:=(win0,win1,win2)::pRoots
def pHi:Fin 3→ZP:=![inc mP 1,inc mP 1,inc mP 1]
def hiNat (n:ℕ)(v:Fin 3):ℕ:=M n+(![1,1,1]:Fin 3→ℕ) v
def skipMask:Fin 3→Fin 3→Bool:=![![false,true,false],![false,true,false],![false,true,false]]
theorem hi_eval (n:ℕ)(v:Fin 3):evaluate (pHi v) n=hiNat n v:=by
  fin_cases v <;> simp [pHi,hiNat,eval_inc,eval_M]
theorem hi_bounds (n:ℕ)(v:Fin 3):M n+1≤hiNat n v∧hiNat n v≤M n+2:=by
  fin_cases v <;> simp [hiNat] <;> omega
theorem ext_root_lists_eval (n:ℕ):
    (∀y∈extPRoots,∃a∈extRoots n,evalPT y n=castTriple a)∧
    (∀a∈extRoots n,∃y∈extPRoots,evalPT y n=castTriple a)∧
    (∀a∈extRoots n,a.1≤a.2.1∧a.2.1≤a.2.2):=
  prepend_root_lists_eval n (win0,win1,win2) (win n) pRoots (roots n) (win_eval n) (win_sorted n) (root_lists_eval n)
theorem ext_contact (n:ℕ)(i:Fin 4):forbiddenTypes (extRoots n) (rootsAt n i):=by
  unfold forbiddenTypes sortOfTriple extRoots
  rw [sort_triple_eq (rootsAt_sorted n i).1 (rootsAt_sorted n i).2]
  exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
theorem ext_winner (n:ℕ):forbiddenTypes (extRoots n) (win n):=by
  unfold forbiddenTypes sortOfTriple extRoots
  rw [sort_triple_eq (win_sorted n).1 (win_sorted n).2]
  exact List.mem_cons_self
theorem ext_active (n:ℕ)(q:ℕ)(hq:J n-1<q)(hq':q<J n+1):
    forbiddenTypes (extRoots n) (0,0,q):=by
  have E:q=J n:=by omega
  subst q
  exact ext_contact n 0
theorem ext_skip (n:ℕ)(v o:Fin 3)(hs:skipMask v o=true):
    forbiddenTypes (extRoots n) (balancedTriple v (M n-1+o.val)):=by
  fin_cases v <;> fin_cases o <;> norm_num [skipMask] at hs
  · have E:balancedTriple (0:Fin 3) (M n-1+(1:Fin 3).val)=rootsAt n 2:=by
      simp [balancedTriple,rootsAt,win,M,J,L] <;> omega
    change forbiddenTypes (extRoots n) (balancedTriple (0:Fin 3) (M n-1+(1:Fin 3).val))
    rw [E];exact ext_contact n 2
  · have E:balancedTriple (1:Fin 3) (M n-1+(1:Fin 3).val)=rootsAt n 3:=by
      simp [balancedTriple,rootsAt,win,M,J,L] <;> omega
    change forbiddenTypes (extRoots n) (balancedTriple (1:Fin 3) (M n-1+(1:Fin 3).val))
    rw [E];exact ext_contact n 3
  · have E:balancedTriple (2:Fin 3) (M n-1+(1:Fin 3).val)=win n:=by
      simp [balancedTriple,rootsAt,win,M,J,L] <;> omega
    change forbiddenTypes (extRoots n) (balancedTriple (2:Fin 3) (M n-1+(1:Fin 3).val))
    rw [E];exact ext_winner n
theorem ext_checks (u:Fin 16):
    extendedPolynomialCheck (shiftCoeff (explicitQ u)) LP mP jP 1 1 pHi skipMask:=by
  fin_cases u <;> decide
theorem ext_neighbors (u:Fin 16):pNeighborCheck (shiftCoeff (explicitQ u)) LP extPRoots=true:=by
  fin_cases u <;> decide
theorem strict_signed_grid (n:ℕ)(u:Fin 16)(x:SortedGrid (L n))(out:∀i,x≠c n i)(hv:x≠vstar n):
    0≤(evalCoeff (shiftCoeff (pComparison p AP Bpoly Pstar (maskSign u))) n).R
       (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:=by
  rw [explicitQ_eq]
  have H:=extendedCert_of_poly (p:=shiftCoeff (explicitQ u)) (LP:=LP) (mP:=mP) (jP:=jP)
    (ℓ:=1) (r:=1) (H:=pHi) (hi:=hiNat n) (skip:=skipMask)
    (F:=forbiddenTypes (extRoots n)) n (by positivity)
    (eval_L n) (eval_M n) (eval_J n) (hi_eval n)
    (by unfold M;omega) (by unfold M L;omega) (by unfold J L;omega)
    (by decide) (by decide) (ext_active n) (ext_contact n 1)
    (hi_bounds n) (ext_skip n) (ext_checks u)
  have hF:¬forbiddenTypes (extRoots n) (toTriple x):=by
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
  have R:=ext_root_lists_eval n
  exact extended_cert_grid H (forbiddenTypes_sym _)
    (fun i j k ij jk hk N near=>pNeighbor_grid (by positivity) (ext_neighbors u) (eval_L n) _ R.1 R.2.1 R.2.2 i j k ij jk hk N near)
    _ _ _ (toTriple_le x).1 (toTriple_le x).2.1 (toTriple_le x).2.2 hF
theorem strict_ratio (n:ℕ):
    ∀x:SortedGrid (L n),(∀i,x≠c n i)→x≠vstar n→
      1≤gridNormNumerator (c n) (vstar n)*gridResidual (z n) x-gridResidual (z n) (vstar n)*gridNormNumerator (c n) x:=by
  apply strict_ratio_from_signed_comparison (z n) (c n) (vstar n) p AP Bpoly Pstar n
    (coeff_eq n) (matrix_eq n) (bpoly_eval n) (pstar_eval n)
  intro σ x hx hv
  obtain ⟨u,rfl⟩:=maskSign_surj σ
  exact strict_signed_grid n u x hx hv
#print axioms strict_ratio
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability01
