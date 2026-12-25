import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite068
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

def coeff : Coeff := integerCoeff (359721228352:ℤ) (-12420097304:ℤ) (107207020:ℤ) (286223698:ℤ) (10443251:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,58],![68,68,68],![22,22,23],![22,23,23]]
def weights : Fin 4→ℝ := ![413032,74233,5965368,24877120]
def mass : RawMassCert 68 counts weights 31329753 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 68 (359721228352:ℤ) (-12420097304:ℤ) (107207020:ℤ) (286223698:ℤ) (10443251:ℤ):=by decide
theorem optimum:threeOpt 68=exactGridValue 68 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 68 (359721228352:ℤ) (-12420097304:ℤ) (107207020:ℤ) (286223698:ℤ) (10443251:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 68:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,58),(68,68,68),(22,22,23),(22,23,23)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=20886502:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(23,23,23)
def vstar:SortedGrid 68:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[359721228352],[-12420097304],[107207020],[286223698],[10443251]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[58]),([68],[68],[68]),([22],[22],[23]),([22],[23],[23])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [58],pFeature [68] [68] [68],pFeature [22] [22] [23],pFeature [22] [23] [23]]
def winFeature:Fin 4→ZP:=pFeature [23] [23] [23]
def winSign:Fin 4→Bool:=![false,true,false,true]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [23] [23] [23]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[29790761019178949888],[-1028585808831806176],[8878482726832880],[23703971612150312],[864870822969244]⟩,⟨[29790761451114382088],[-1028585804689202926],[8877910955526530],[23704543291398812],[864870822969244]⟩,⟨[29790290851569297788],[-1028571877257076426],[8878382291718530],[23703762456715112],[864870822969244]⟩,⟨[29790291283504729988],[-1028571873114473176],[8877810520412180],[23704334135963612],[864870822969244]⟩,⟨[29596065785078374688],[-1024768389626451976],[8870541264344780],[23669809680478112],[864870822969244]⟩,⟨[29596066217013806888],[-1024768385483848726],[8869969493038430],[23670381359726612],[864870822969244]⟩,⟨[29595595617468722588],[-1024754458051722226],[8870440829230430],[23669600525042912],[864870822969244]⟩,⟨[29595596049404154788],[-1024754453909118976],[8869869057924080],[23670172204291412],[864870822969244]⟩,⟨[29984003222485604288],[-1032417163754493376],[8887096395741680],[23737771020009212],[864870822969244]⟩,⟨[29984003654421036488],[-1032417159611890126],[8886524624435330],[23738342699257712],[864870822969244]⟩,⟨[29983533054875952188],[-1032403232179763626],[8886995960627330],[23737561864574012],[864870822969244]⟩,⟨[29983533486811384388],[-1032403228037160376],[8886424189320980],[23738133543822512],[864870822969244]⟩,⟨[29789307988385029088],[-1028599744549139176],[8879154933253580],[23703609088337012],[864870822969244]⟩,⟨[29789308420320461288],[-1028599740406535926],[8878583161947230],[23704180767585512],[864870822969244]⟩,⟨[29788837820775376988],[-1028585812974409426],[8879054498139230],[23703399932901812],[864870822969244]⟩,⟨[29788838252710809188],[-1028585808831806176],[8878482726832880],[23703971612150312],[864870822969244]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 68 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 68) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=82816244:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=82816244 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=46028925:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=46028925 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 68)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 68,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/31329753
def sharpK:ℝ:=6510019308352/46028925
theorem sharp_stability:
    (∀q:Law (Ground 3 68),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 68-expect q coverage)) ∧
    ∃q:Law (Ground 3 68),IsPI q (fun _=>1/3)∧0<threeOpt 68-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 68-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(68:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite068
