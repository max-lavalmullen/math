import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite071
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

def coeff : Coeff := integerCoeff (493907772713:ℤ) (-16328394852:ℤ) (134943379:ℤ) (360331697:ℤ) (12589735:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,61],![71,71,71],![23,23,24],![23,24,24]]
def weights : Fin 4→ℝ := ![470446,85955,7501150,29711654]
def mass : RawMassCert 71 counts weights 37769205 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 71 (493907772713:ℤ) (-16328394852:ℤ) (134943379:ℤ) (360331697:ℤ) (12589735:ℤ):=by decide
theorem optimum:threeOpt 71=exactGridValue 71 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 71 (493907772713:ℤ) (-16328394852:ℤ) (134943379:ℤ) (360331697:ℤ) (12589735:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 71:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,61),(71,71,71),(23,23,24),(23,24,24)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=25179470:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(0,0,60)
def vstar:SortedGrid 71:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[493907772713],[-16328394852],[134943379],[360331697],[12589735]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[61]),([71],[71],[71]),([23],[23],[24]),([23],[24],[24])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [61],pFeature [71] [71] [71],pFeature [23] [23] [24],pFeature [23] [24] [24]]
def winFeature:Fin 4→ZP:=pFeature [0] [0] [60]
def winSign:Fin 4→Bool:=![true,true,true,false]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [0] [0] [60]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[61042504170964020848],[-2018040950000467392],[16677773119877584],[44533717289430512],[1555976629052560]⟩,⟨[61042504173479053280],[-2018040949977344050],[16677769789624350],[44533720619191760],[1555976629052560]⟩,⟨[61042501138937940468],[-2018040863981635152],[16677772524574524],[44533716054545652],[1555976629052560]⟩,⟨[61042501141452972900],[-2018040863958511810],[16677769194321290],[44533719384306900],[1555976629052560]⟩,⟨[61041194053892635748],[-2018016347610795312],[16677721889375404],[44533508638167912],[1555976629052560]⟩,⟨[61041194056407668180],[-2018016347587671970],[16677718559122170],[44533511967929160],[1555976629052560]⟩,⟨[61041191021866555368],[-2018016261591963072],[16677721294072344],[44533507403283052],[1555976629052560]⟩,⟨[61041191024381587800],[-2018016261568839730],[16677717963819110],[44533510733044300],[1555976629052560]⟩,⟨[61043804929599726476],[-2018065638432095054],[16677828275936058],[44533923845816724],[1555976629052560]⟩,⟨[61043804932114758908],[-2018065638408971712],[16677824945682824],[44533927175577972],[1555976629052560]⟩,⟨[61043801897573646096],[-2018065552413262814],[16677827680632998],[44533922610931864],[1555976629052560]⟩,⟨[61043801900088678528],[-2018065552390139472],[16677824350379764],[44533925940693112],[1555976629052560]⟩,⟨[61042494812528341376],[-2018041036042422974],[16677777045433878],[44533715194554124],[1555976629052560]⟩,⟨[61042494815043373808],[-2018041036019299632],[16677773715180644],[44533718524315372],[1555976629052560]⟩,⟨[61042491780502260996],[-2018040950023590734],[16677776450130818],[44533713959669264],[1555976629052560]⟩,⟨[61042491783017293428],[-2018040950000467392],[16677773119877584],[44533717289430512],[1555976629052560]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 71 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 71) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=123590896:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=123590896 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=245993:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=245993 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 71)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 71,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/37769205
def sharpK:ℝ:=52912130596/1177
theorem sharp_stability:
    (∀q:Law (Ground 3 71),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 71-expect q coverage)) ∧
    ∃q:Law (Ground 3 71),IsPI q (fun _=>1/3)∧0<threeOpt 71-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 71-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(71:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite071
