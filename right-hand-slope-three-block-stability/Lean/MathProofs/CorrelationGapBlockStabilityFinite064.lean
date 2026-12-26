import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite064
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

def coeff : Coeff := integerCoeff (3770585280:ℤ) (-137474561:ℤ) (1253063:ℤ) (3349342:ℤ) (129432:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,55],![64,64,64],![21,21,21],![21,21,22]]
def weights : Fin 4→ℝ := ![28896,5267,414112,1638816]
def mass : RawMassCert 64 counts weights 2087091 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 64 (3770585280:ℤ) (-137474561:ℤ) (1253063:ℤ) (3349342:ℤ) (129432:ℤ):=by decide
theorem optimum:threeOpt 64=exactGridValue 64 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 64 (3770585280:ℤ) (-137474561:ℤ) (1253063:ℤ) (3349342:ℤ) (129432:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 64:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,55),(64,64,64),(21,21,21),(21,21,22)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=16696728:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(21,22,22)
def vstar:SortedGrid 64:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[3770585280],[-137474561],[1253063],[3349342],[129432]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[55]),([64],[64],[64]),([21],[21],[21]),([21],[21],[22])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [55],pFeature [64] [64] [64],pFeature [21] [21] [21],pFeature [21] [21] [22]]
def winFeature:Fin 4→ZP:=pFeature [21] [22] [22]
def winSign:Fin 4→Bool:=![false,true,false,true]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [21] [22] [22]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[249523940711485440],[-9097578137339328],[82923258460224],[221647556697216],[8565350017536]⟩,⟨[249523284029080320],[-9097564293588228],[82916255150844],[221654397138936],[8565350017536]⟩,⟨[249518796062991840],[-9097416061291908],[82922012333244],[221644973540376],[8565350017536]⟩,⟨[249518139380586720],[-9097402217540808],[82915009023864],[221651813982096],[8565350017536]⟩,⟨[247522197479927040],[-9055876710060348],[82826783991204],[221255348646216],[8565350017536]⟩,⟨[247521540797521920],[-9055862866309248],[82819780681824],[221262189087936],[8565350017536]⟩,⟨[247517052831433440],[-9055714634012928],[82825537864224],[221252765489376],[8565350017536]⟩,⟨[247516396149028320],[-9055700790261828],[82818534554844],[221259605931096],[8565350017536]⟩,⟨[251510404986973440],[-9139455484416828],[83027982365604],[222035507463336],[8565350017536]⟩,⟨[251509748304568320],[-9139441640665728],[83020979056224],[222042347905056],[8565350017536]⟩,⟨[251505260338479840],[-9139293408369408],[83026736238624],[222032924306496],[8565350017536]⟩,⟨[251504603656074720],[-9139279564618308],[83019732929244],[222039764748216],[8565350017536]⟩,⟨[249508661755415040],[-9097754057137848],[82931507896584],[221643299412336],[8565350017536]⟩,⟨[249508005073009920],[-9097740213386748],[82924504587204],[221650139854056],[8565350017536]⟩,⟨[249503517106921440],[-9097591981090428],[82930261769604],[221640716255496],[8565350017536]⟩,⟨[249502860424516320],[-9097578137339328],[82923258460224],[221647556697216],[8565350017536]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 64 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 64) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=66176448:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=66176448 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=631270:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=631270 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 64)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 64,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/2087091
def sharpK:ℝ:=1445646565376/13572305
theorem sharp_stability:
    (∀q:Law (Ground 3 64),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 64-expect q coverage)) ∧
    ∃q:Law (Ground 3 64),IsPI q (fun _=>1/3)∧0<threeOpt 64-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 64-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(64:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite064
