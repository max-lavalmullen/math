import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite083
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

def coeff : Coeff := integerCoeff (2924487924244:ℤ) (-82634239296:ℤ) (583722092:ℤ) (1558885732:ℤ) (46573004:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,71],![83,83,83],![27,27,28],![27,28,28]]
def weights : Fin 4→ℝ := ![1506284,271708,27028120,110912900]
def mass : RawMassCert 83 counts weights 139719012 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 83 (2924487924244:ℤ) (-82634239296:ℤ) (583722092:ℤ) (1558885732:ℤ) (46573004:ℤ):=by decide
theorem optimum:threeOpt 83=exactGridValue 83 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 83 (2924487924244:ℤ) (-82634239296:ℤ) (583722092:ℤ) (1558885732:ℤ) (46573004:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 83:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,71),(83,83,83),(27,27,28),(27,28,28)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=46573004:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(28,28,28)
def vstar:SortedGrid 83:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[2924487924244],[-82634239296],[583722092],[1558885732],[46573004]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[71]),([83],[83],[83]),([27],[27],[28]),([27],[28],[28])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [71],pFeature [83] [83] [83],pFeature [27] [27] [28],pFeature [27] [28] [28]]
def winFeature:Fin 4→ZP:=pFeature [28] [28] [28]
def winSign:Fin 4→Bool:=![false,true,false,true]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [28] [28] [28]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[540909215580979692352],[-15283913873327059968],[107964425595167936],[288329335021781056],[8614077990218432]⟩,⟨[540909219134491241632],[-15283913845294481768],[107959715612347096],[288334044494918656],[8614077990218432]⟩,⟨[540903387799612810592],[-15283772589132931968],[107963591753387296],[288327600060032096],[8614077990218432]⟩,⟨[540903391353124359872],[-15283772561100353768],[107958881770566456],[288332309533169696],[8614077990218432]⟩,⟨[537971550427192733152],[-15236723553917497408],[107882527653431776],[287984817693802496],[8614077990218432]⟩,⟨[537971553980704282432],[-15236723525884919208],[107877817670610936],[287989527166940096],[8614077990218432]⟩,⟨[537965722645825851392],[-15236582269723369408],[107881693811651136],[287983082732053536],[8614077990218432]⟩,⟨[537965726199337400672],[-15236582241690791208],[107876983828830296],[287987792205191136],[8614077990218432]⟩,⟨[543828967483046731072],[-15331245504963328728],[108051867361505576],[288670877838370976],[8614077990218432]⟩,⟨[543828971036558280352],[-15331245476930750528],[108047157378684736],[288675587311508576],[8614077990218432]⟩,⟨[543823139701679849312],[-15331104220769200728],[108051033519724936],[288669142876622016],[8614077990218432]⟩,⟨[543823143255191398592],[-15331104192736622528],[108046323536904096],[288673852349759616],[8614077990218432]⟩,⟨[540891302329259771872],[-15284055185553766168],[107969969419769416],[288326360510392416],[8614077990218432]⟩,⟨[540891305882771321152],[-15284055157521187968],[107965259436948576],[288331069983530016],[8614077990218432]⟩,⟨[540885474547892890112],[-15283913901359638168],[107969135577988776],[288324625548643456],[8614077990218432]⟩,⟨[540885478101404439392],[-15283913873327059968],[107964425595167936],[288329335021781056],[8614077990218432]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 83 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 83) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=184958608:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=184958608 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=254841620:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=254841620 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 83)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 83,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/139719012
def sharpK:ℝ:=13219615949062/63710405
theorem sharp_stability:
    (∀q:Law (Ground 3 83),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 83-expect q coverage)) ∧
    ∃q:Law (Ground 3 83),IsPI q (fun _=>1/3)∧0<threeOpt 83-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 83-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(83:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite083
