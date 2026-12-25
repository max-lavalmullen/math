import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite104
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def coeff : Coeff := integerCoeff (14210028716000:ℤ) (-320116696420:ℤ) (1802847780:ℤ) (4815824900:ℤ) (114766150:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,89],![104,104,104],![34,34,35],![34,35,35]]
def weights : Fin 4→ℝ := ![2970656,534770,66672320,274120704]
def mass : RawMassCert 104 counts weights 344298450 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 104 (14210028716000:ℤ) (-320116696420:ℤ) (1802847780:ℤ) (4815824900:ℤ) (114766150:ℤ):=by decide
theorem optimum:threeOpt 104=exactGridValue 104 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 104 (14210028716000:ℤ) (-320116696420:ℤ) (1802847780:ℤ) (4815824900:ℤ) (114766150:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 104:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,89),(104,104,104),(34,34,35),(34,35,35)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=114766150:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(35,35,35)
def vstar:SortedGrid 104:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[14210028716000],[-320116696420],[1802847780],[4815824900],[114766150]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[89]),([104],[104],[104]),([34],[34],[35]),([34],[35],[35])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [89],pFeature [104] [104] [104],pFeature [34] [34] [35],pFeature [34] [35] [35]]
def winFeature:Fin 4→ZP:=pFeature [35] [35] [35]
def winSign:Fin 4→Bool:=![false,true,false,true]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [35] [35] [35]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[6485930015738068480000],[-146111913729744857600],[822879725566118400],[2198102755012672000],[52383090277472000]⟩,⟨[6485930033188439236000],[-146111913619481525900],[822856568668442100],[2198125910312329000],[52383090277472000]⟩,⟨[6485884824151769305000],[-146111040444157793600],[822875618656517400],[2198094205609417000],[52383090277472000]⟩,⟨[6485884841602140061000],[-146111040333894461900],[822852461758841100],[2198117360909074000],[52383090277472000]⟩,⟨[6457456457672862460000],[-145746873458898826100],[822372841834254900],[2195977149640777000],[52383090277472000]⟩,⟨[6457456475123233216000],[-145746873348635494400],[822349684936578600],[2196000304940434000],[52383090277472000]⟩,⟨[6457411266086563285000],[-145746000173311762100],[822368734924653900],[2195968600237522000],[52383090277472000]⟩,⟨[6457411283536934041000],[-145746000063048430400],[822345578026977600],[2195991755537179000],[52383090277472000]⟩,⟨[6514265349416516224000],[-146477827396441284800],[823413873105259200],[2200213754488165000],[52383090277472000]⟩,⟨[6514265366866886980000],[-146477827286177953100],[823390716207582900],[2200236909787822000],[52383090277472000]⟩,⟨[6514220157830217049000],[-146476954110854220800],[823409766195658200],[2200205205084910000],[52383090277472000]⟩,⟨[6514220175280587805000],[-146476954000590889100],[823386609297981900],[2200228360384567000],[52383090277472000]⟩,⟨[6485791791351310204000],[-146112787125595253300],[822906989373395700],[2198088149116270000],[52383090277472000]⟩,⟨[6485791808801680960000],[-146112787015331921600],[822883832475719400],[2198111304415927000],[52383090277472000]⟩,⟨[6485746599765011029000],[-146111913840008189300],[822902882463794700],[2198079599713015000],[52383090277472000]⟩,⟨[6485746617215381785000],[-146111913729744857600],[822879725566118400],[2198102755012672000],[52383090277472000]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 104 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 104) pRoots=true:=by
  fin_cases u <;> decide
theorem coeff_eq:evalCoeff ppCoeff 0=coeff:=by norm_num [evalCoeff,ppCoeff,evaluate,coeff,integerCoeff]
theorem matrix_eq:evalMat AP 0=gridMatrix c:=by
  ext i k
  unfold gridMatrix gridFeature
  rw [c_triple]
  fin_cases i <;> fin_cases k <;> norm_num [evalMat,AP,pFeature,rootsAt,eval_const,eval_inc,eval_dec,eval_add,eval_mul,eval_sq,evaluate,tripleS,tripleD,tripleC]
theorem win_feature:(fun k=>evaluate (winFeature k) 0)=gridFeature vstar:=by
  ext k;fin_cases k <;> norm_num [winFeature,pFeature,gridFeature,vstar,toTriple_tripleToGrid,win,eval_const,eval_add,eval_mul,eval_sq,evaluate,tripleS,tripleD,tripleC]
theorem win_signs:∀i:Fin 4,nonneg (scale (pSign (winSign i)) (pCramer AP winFeature i))=true:=by intro i;fin_cases i <;> decide
theorem bpoly_eval:evaluate Bpoly 0=gridNormNumerator c vstar:=
  signed_norm_from_poly c vstar AP winFeature winSign 0 (by norm_num) matrix_eq win_feature win_signs
theorem bpoly_exact:evaluate Bpoly 0=456433280:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=456433280 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=799009650:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=799009650 from by decide)
theorem rootsAt_eval (i:Fin 4):evalPT (pRootsAt i) 0=castTriple (rootsAt i):=by
  fin_cases i <;> norm_num [evalPT,pRootsAt,rootsAt,castTriple,evaluate]
theorem root_lists_eval:
    (∀y∈pRoots,∃a∈roots,evalPT y 0=castTriple a)∧
    (∀a∈roots,∃y∈pRoots,evalPT y 0=castTriple a)∧
    (∀a∈roots,a.1≤a.2.1∧a.2.1≤a.2.2):=by
  simp only [pRoots,roots,List.mem_ofFn]
  refine ⟨?_,?_,?_⟩
  · intro y ⟨i,E⟩;subst y;exact ⟨rootsAt i,⟨i,rfl⟩,rootsAt_eval i⟩
  · intro y ⟨i,E⟩;subst y;exact ⟨pRootsAt i,⟨i,rfl⟩,rootsAt_eval i⟩
  · intro y ⟨i,E⟩;subst y;fin_cases i <;> norm_num [rootsAt]
theorem signed_grid (u:Fin 16)(x:SortedGrid 104)(out:∀i,x≠c i):
    0≤(evalCoeff (pComparison ppCoeff AP Bpoly Pstar (maskSign u)) 0).R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:=by
  rw [explicitQ_eq]
  have hF:¬forbiddenTypes roots (toTriple x):=by
    intro N
    unfold forbiddenTypes sortOfTriple at N
    rw [sort_triple_eq (toTriple_sorted x).1 (toTriple_sorted x).2] at N
    obtain ⟨i,E⟩:=List.mem_ofFn.mp N
    apply out i
    apply toTriple_injective
    rw [c_triple]
    exact E.symm
  have H:=all_checks u
  exact finitePoly_grid H.1 H.2.1 H.2.2 root_lists_eval.1 root_lists_eval.2.1 root_lists_eval.2.2
    _ _ _ (toTriple_le x).1 (toTriple_le x).2.1 (toTriple_le x).2.2 hF
theorem chosen_ratio:∀x:SortedGrid 104,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/344298450
def sharpK:ℝ:=25671268253696/79900965
theorem sharp_stability:
    (∀q:Law (Ground 3 104),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 104-expect q coverage)) ∧
    ∃q:Law (Ground 3 104),IsPI q (fun _=>1/3)∧0<threeOpt 104-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 104-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(104:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite104
