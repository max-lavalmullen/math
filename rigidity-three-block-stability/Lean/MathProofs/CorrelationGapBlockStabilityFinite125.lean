import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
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

def coeff : Coeff := integerCoeff (51558985412250:ℤ) (-965709411516:ℤ) (4521960138:ℤ) (12081044382:ℤ) (239454102:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,107],![125,125,125],![41,41,42],![41,42,42]]
def weights : Fin 4→ℝ := ![5166500,928806,139204500,573062500]
def mass : RawMassCert 125 counts weights 718362306 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 125 (51558985412250:ℤ) (-965709411516:ℤ) (4521960138:ℤ) (12081044382:ℤ) (239454102:ℤ):=by decide
theorem optimum:threeOpt 125=exactGridValue 125 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 125 (51558985412250:ℤ) (-965709411516:ℤ) (4521960138:ℤ) (12081044382:ℤ) (239454102:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 125:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,107),(125,125,125),(41,41,42),(41,42,42)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=239454102:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(42,42,42)
def vstar:SortedGrid 125:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[51558985412250],[-965709411516],[4521960138],[12081044382],[239454102]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[107]),([125],[125],[125]),([41],[41],[42]),([41],[42],[42])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [107],pFeature [125] [125] [125],pFeature [41] [41] [42],pFeature [41] [42] [42]]
def winFeature:Fin 4→ZP:=pFeature [42] [42] [42]
def winSign:Fin 4→Bool:=![false,true,false,true]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [42] [42] [42]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[49147997747974514334000],[-920551162961973448224],[4310505431824320432],[11516113774004632848],[228256812498158928]⟩,⟨[49147997811729635421000],[-920551162625994079956],[4310420760975572700],[11516198440805436384],[228256812498158928]⟩,⟨[49147758319758319018008],[-920547316670165516160],[4310490397759576488],[11516082467204220984],[228256812498158928]⟩,⟨[49147758383513440105008],[-920547316334186147892],[4310405726910828756],[11516167134005024520],[228256812498158928]⟩,⟨[48966977441033594271000],[-918620299215219769056],[4308270990915793608],[11506763071487203200],[228256812498158928]⟩,⟨[48966977504788715358000],[-918620298879240400788],[4308186320067045876],[11506847738288006736],[228256812498158928]⟩,⟨[48966738012817398955008],[-918616452923411836992],[4308255956851049664],[11506731764686791336],[228256812498158928]⟩,⟨[48966738076572520042008],[-918616452587432468724],[4308171286002301932],[11506816431487594872],[228256812498158928]⟩,⟨[49328288122534109334000],[-922485873336514427724],[4312839577646338932],[11525411116521670824],[228256812498158928]⟩,⟨[49328288186289230421000],[-922485873000535059456],[4312754906797591200],[11525495783322474360],[228256812498158928]⟩,⟨[49328048694317914018008],[-922482027044706495660],[4312824543581594988],[11525379809721258960],[228256812498158928]⟩,⟨[49328048758073035105008],[-922482026708727127392],[4312739872732847256],[11525464476522062496],[228256812498158928]⟩,⟨[49147267815593189271000],[-920555009589760748556],[4310605136737812108],[11516060414004241176],[228256812498158928]⟩,⟨[49147267879348310358000],[-920555009253781380288],[4310520465889064376],[11516145080805044712],[228256812498158928]⟩,⟨[49147028387376993955008],[-920551163297952816492],[4310590102673068164],[11516029107203829312],[228256812498158928]⟩,⟨[49147028451132115042008],[-920551162961973448224],[4310505431824320432],[11516113774004632848],[228256812498158928]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 125 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 125) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=953238264:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=953238264 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=2023972098:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=2023972098 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 125)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 125,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/718362306
def sharpK:ℝ:=155149457031250/337328683
theorem sharp_stability:
    (∀q:Law (Ground 3 125),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 125-expect q coverage)) ∧
    ∃q:Law (Ground 3 125),IsPI q (fun _=>1/3)∧0<threeOpt 125-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 125-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(125:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
