import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite036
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

def coeff : Coeff := integerCoeff (738720:ℤ) (-49104:ℤ) (816:ℤ) (2170:ℤ) (151:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,30],![36,36,36],![11,12,12],![12,12,12]]
def weights : Fin 4→ℝ := ![12,2,72,367]
def mass : RawMassCert 36 counts weights 453 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 36 (738720:ℤ) (-49104:ℤ) (816:ℤ) (2170:ℤ) (151:ℤ):=by decide
theorem optimum:threeOpt 36=exactGridValue 36 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 36 (738720:ℤ) (-49104:ℤ) (816:ℤ) (2170:ℤ) (151:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 36:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,30),(36,36,36),(11,12,12),(12,12,12)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=1565568:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(11,11,12)
def vstar:SortedGrid 36:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[738720],[-49104],[816],[2170],[151]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[30]),([36],[36],[36]),([11],[12],[12]),([12],[12],[12])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [30],pFeature [36] [36] [36],pFeature [11] [12] [12],pFeature [12] [12] [12]]
def winFeature:Fin 4→ZP:=pFeature [11] [11] [12]
def winSign:Fin 4→Bool:=![false,true,true,false]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [11] [11] [12]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[4707380914560],[-312907776192],[5199835968],[13827995160],[962224548]⟩,⟨[4707447725952],[-312910250688],[5198598720],[13829283960],[962224548]⟩,⟨[4707111813120],[-312892619904],[5199629760],[13827561264],[962224548]⟩,⟨[4707178624512],[-312895094400],[5198392512],[13828850064],[962224548]⟩,⟨[4647250661760],[-310680729792],[5192412480],[13789021848],[962224548]⟩,⟨[4647317473152],[-310683204288],[5191175232],[13790310648],[962224548]⟩,⟨[4646981560320],[-310665573504],[5192206272],[13788587952],[962224548]⟩,⟨[4647048371712],[-310668048000],[5190969024],[13789876752],[962224548]⟩,⟨[4766592510720],[-315147504384],[5208702912],[13866113568],[962224548]⟩,⟨[4766659322112],[-315149978880],[5207465664],[13867402368],[962224548]⟩,⟨[4766323409280],[-315132348096],[5208496704],[13865679672],[962224548]⟩,⟨[4766390220672],[-315134822592],[5207259456],[13866968472],[962224548]⟩,⟨[4706462257920],[-312920457984],[5201279424],[13827140256],[962224548]⟩,⟨[4706529069312],[-312922932480],[5200042176],[13828429056],[962224548]⟩,⟨[4706193156480],[-312905301696],[5201073216],[13826706360],[962224548]⟩,⟨[4706259967872],[-312907776192],[5199835968],[13827995160],[962224548]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 36 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 36) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=6372348:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=6372348 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=358:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=358 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 36)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 36,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/453
def sharpK:ℝ:=14337783/358
theorem sharp_stability:
    (∀q:Law (Ground 3 36),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 36-expect q coverage)) ∧
    ∃q:Law (Ground 3 36),IsPI q (fun _=>1/3)∧0<threeOpt 36-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 36-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(36:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite036
