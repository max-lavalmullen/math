import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite050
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

def coeff : Coeff := integerCoeff (42392126200:ℤ) (-1994938208:ℤ) (23466856:ℤ) (62626408:ℤ) (3110807:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,43],![50,50,50],![16,16,17],![16,17,17]]
def weights : Fin 4→ℝ := ![163300,30121,1869000,7270000]
def mass : RawMassCert 50 counts weights 9332421 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 50 (42392126200:ℤ) (-1994938208:ℤ) (23466856:ℤ) (62626408:ℤ) (3110807:ℤ):=by decide
theorem optimum:threeOpt 50=exactGridValue 50 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 50 (42392126200:ℤ) (-1994938208:ℤ) (23466856:ℤ) (62626408:ℤ) (3110807:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 50:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,43),(50,50,50),(16,16,17),(16,17,17)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=6221614:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(0,0,42)
def vstar:SortedGrid 50:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[42392126200],[-1994938208],[23466856],[62626408],[3110807]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[43]),([50],[50],[50]),([16],[16],[17]),([16],[17],[17])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [43],pFeature [50] [50] [50],pFeature [16] [16] [17],pFeature [16] [17] [17]]
def winFeature:Fin 4→ZP:=pFeature [0] [0] [42]
def winSign:Fin 4→Bool:=![true,true,true,false]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [0] [0] [42]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[1284601308792893600],[-60452269387652224],[711112101068768],[1897757269881824],[94266249462196]⟩,⟨[1284601310095678400],[-60452269370792656],[711110380881936],[1897758989557760],[94266249462196]⟩,⟨[1284600537741497856],[-60452238231170560],[711111793509376],[1897756633305408],[94266249462196]⟩,⟨[1284600539044282656],[-60452238214310992],[711110073322544],[1897758352981344],[94266249462196]⟩,⟨[1284365264648518400],[-60445975259796656],[711093386437392],[1897681574508672],[94266249462196]⟩,⟨[1284365265951303200],[-60445975242937088],[711091666250560],[1897683294184608],[94266249462196]⟩,⟨[1284364493597122656],[-60445944103314992],[711093078878000],[1897680937932256],[94266249462196]⟩,⟨[1284364494899907456],[-60445944086455424],[711091358691168],[1897682657608192],[94266249462196]⟩,⟨[1284834944088173600],[-60458594688849024],[711132843446368],[1897831882155456],[94266249462196]⟩,⟨[1284834945390958400],[-60458594671989456],[711131123259536],[1897833601831392],[94266249462196]⟩,⟨[1284834173036777856],[-60458563532367360],[711132535886976],[1897831245579040],[94266249462196]⟩,⟨[1284834174339562656],[-60458563515507792],[711130815700144],[1897832965254976],[94266249462196]⟩,⟨[1284598899943798400],[-60452300560993456],[711114128814992],[1897756186782304],[94266249462196]⟩,⟨[1284598901246583200],[-60452300544133888],[711112408628160],[1897757906458240],[94266249462196]⟩,⟨[1284598128892402656],[-60452269404511792],[711113821255600],[1897755550205888],[94266249462196]⟩,⟨[1284598130195187456],[-60452269387652224],[711112101068768],[1897757269881824],[94266249462196]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 50 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 50) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=30302828:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=30302828 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=255448:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=255448 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 50)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 50,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/9332421
def sharpK:ℝ:=118370421875/31931
theorem sharp_stability:
    (∀q:Law (Ground 3 50),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 50-expect q coverage)) ∧
    ∃q:Law (Ground 3 50),IsPI q (fun _=>1/3)∧0<threeOpt 50-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 50-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(50:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite050
