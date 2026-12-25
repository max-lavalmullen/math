import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite052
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

def coeff : Coeff := integerCoeff (1100275020:ℤ) (-49378081:ℤ) (553945:ℤ) (1480646:ℤ) (70422:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,45],![52,52,52],![17,17,17],![17,17,18]]
def weights : Fin 4→ℝ := ![61880,11499,762736,2861040]
def mass : RawMassCert 52 counts weights 3697155 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 52 (1100275020:ℤ) (-49378081:ℤ) (553945:ℤ) (1480646:ℤ) (70422:ℤ):=by decide
theorem optimum:threeOpt 52=exactGridValue 52 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 52 (1100275020:ℤ) (-49378081:ℤ) (553945:ℤ) (1480646:ℤ) (70422:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 52:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,45),(52,52,52),(17,17,17),(17,17,18)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=7394310:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(0,0,44)
def vstar:SortedGrid 52:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[1100275020],[-49378081],[553945],[1480646],[70422]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[45]),([52],[52],[52]),([17],[17],[17]),([17],[17],[18])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [45],pFeature [52] [52] [52],pFeature [17] [17] [17],pFeature [17] [17] [18]]
def winFeature:Fin 4→ZP:=pFeature [0] [0] [44]
def winSign:Fin 4→Bool:=![true,true,true,false]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [0] [0] [44]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[39240538395786000],[-1761034694208300],[19756060663500],[52806203137800],[2511551334600]⟩,⟨[39240495526312080],[-1761033578826060],[19755494889900],[52806752746440],[2511551334600]⟩,⟨[39240262099671120],[-1761023961136716],[19755958593324],[52805992531464],[2511551334600]⟩,⟨[39240219230197200],[-1761022845754476],[19755392819724],[52806542140104],[2511551334600]⟩,⟨[39152908507873680],[-1758787893626124],[19749405780396],[52780452818376],[2511551334600]⟩,⟨[39152865638399760],[-1758786778243884],[19748840006796],[52781002427016],[2511551334600]⟩,⟨[39152632211758800],[-1758777160554540],[19749303710220],[52780242212040],[2511551334600]⟩,⟨[39152589342284880],[-1758776045172300],[19748737936620],[52780791820680],[2511551334600]⟩,⟨[39327349080474000],[-1763293343244300],[19763383390380],[52831614454920],[2511551334600]⟩,⟨[39327306211000080],[-1763292227862060],[19762817616780],[52832164063560],[2511551334600]⟩,⟨[39327072784359120],[-1763282610172716],[19763281320204],[52831403848584],[2511551334600]⟩,⟨[39327029914885200],[-1763281494790476],[19762715546604],[52831953457224],[2511551334600]⟩,⟨[39239719192561680],[-1761046542662124],[19756728507276],[52805864135496],[2511551334600]⟩,⟨[39239676323087760],[-1761045427279884],[19756162733676],[52806413744136],[2511551334600]⟩,⟨[39239442896446800],[-1761035809590540],[19756626437100],[52805653529160],[2511551334600]⟩,⟨[39239400026972880],[-1761034694208300],[19756060663500],[52806203137800],[2511551334600]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 52 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 52) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=35664300:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=35664300 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=76976:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=76976 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 52)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 52,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/3697155
def sharpK:ℝ:=87792120/283
theorem sharp_stability:
    (∀q:Law (Ground 3 52),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 52-expect q coverage)) ∧
    ∃q:Law (Ground 3 52),IsPI q (fun _=>1/3)∧0<threeOpt 52-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 52-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(52:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite052
