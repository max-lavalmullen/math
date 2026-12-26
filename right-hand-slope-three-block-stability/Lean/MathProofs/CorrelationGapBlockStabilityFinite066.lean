import MathProofs.CorrelationGapBlockFinitePolyBridge
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite066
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

def coeff : Coeff := integerCoeff (292479264:ℤ) (-10481020:ℤ) (93896:ℤ) (250360:ℤ) (9447:ℤ)
def counts : Fin 4→Fin 3→ℕ := ![![0,0,56],![66,66,66],![21,22,22],![22,22,22]]
def weights : Fin 4→ℝ := ![132,23,1716,7576]
def mass : RawMassCert 66 counts weights 9447 := by
  constructor
  · norm_num
  · intro v i;fin_cases v <;> fin_cases i <;> norm_num [counts]
  · intro v;fin_cases v <;> norm_num [weights]
  · norm_num
  all_goals norm_num [weights,counts,countRaw,sum3,sq3,cross3,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem zero : ∀v,coeff.R (counts v 0) (counts v 1) (counts v 2)=0 := by
  intro v;fin_cases v <;> norm_num [coeff,integerCoeff,Coeff.R,poly,counts,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem epos:0<coeff.e:=by norm_num [coeff,integerCoeff]
theorem originalCheck:finiteCheck 66 (292479264:ℤ) (-10481020:ℤ) (93896:ℤ) (250360:ℤ) (9447:ℤ):=by decide
theorem optimum:threeOpt 66=exactGridValue 66 coeff:=
  exact_from_grid_mass epos (finiteCheck_grid 66 (292479264:ℤ) (-10481020:ℤ) (93896:ℤ) (250360:ℤ) (9447:ℤ) (by norm_num) originalCheck) mass zero

def c:Fin 4→SortedGrid 66:=panelGrid counts mass.count_le
def rootsAt:Fin 4→Triple:=![(0,0,56),(66,66,66),(21,22,22),(22,22,22)]
def roots:List Triple:=List.ofFn rootsAt
theorem c_triple (i:Fin 4):toTriple (c i)=rootsAt i:=by rw [c,panelGrid_triple];fin_cases i <;> decide
theorem det_pos:0<(gridMatrix c).det:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem det_eq:(gridMatrix c).det=18289392:=by
  rw [c,panelGrid_matrix,det4]
  simp [featureMatrix,countRaw,counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
theorem c_inj:Function.Injective c:=by
  apply panelGrid_inj
  have E:=det_pos
  rw [c,panelGrid_matrix] at E
  exact E.ne'
def win:Triple:=(21,21,22)
def vstar:SortedGrid 66:=tripleToGrid win (by decide) (by decide)
theorem win_out (i:Fin 4):vstar≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change win=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [win,rootsAt] at H
def ppCoeff:PCoeff:=⟨[292479264],[-10481020],[93896],[250360],[9447]⟩
def pRootsAt:Fin 4→PT:=![([0],[0],[56]),([66],[66],[66]),([21],[22],[22]),([22],[22],[22])]
def pRoots:List PT:=List.ofFn pRootsAt
def AP:Fin 4→Fin 4→ZP:=![pFeature [0] [0] [56],pFeature [66] [66] [66],pFeature [21] [22] [22],pFeature [22] [22] [22]]
def winFeature:Fin 4→ZP:=pFeature [21] [21] [22]
def winSign:Fin 4→Bool:=![false,true,true,false]
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR ppCoeff [21] [21] [22]
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
def explicitQ:Fin 16→PCoeff:=![⟨[21596286290882688],[-773904807625840],[6933157824032],[18486254929120],[697554123324]⟩,⟨[21596335195102272],[-773905795589872],[6932663842016],[18486760138000],[697554123324]⟩,⟨[21595905924730368],[-773893195306176],[6933071751408],[18486075129192],[697554123324]⟩,⟨[21595954828949952],[-773894183270208],[6932577769392],[18486580338072],[697554123324]⟩,⟨[21442922658267264],[-770806552421488],[6926736057824],[18457469249824],[697554123324]⟩,⟨[21442971562486848],[-770807540385520],[6926242075808],[18457974458704],[697554123324]⟩,⟨[21442542292114944],[-770794940101824],[6926649985200],[18457289449896],[697554123324]⟩,⟨[21442591196334528],[-770795928065856],[6926156003184],[18457794658776],[697554123324]⟩,⟨[21748425836062464],[-777013687185824],[6940159644880],[18514715199464],[697554123324]⟩,⟨[21748474740282048],[-777014675149856],[6939665662864],[18515220408344],[697554123324]⟩,⟨[21748045469910144],[-777002074866160],[6940073572256],[18514535399536],[697554123324]⟩,⟨[21748094374129728],[-777003062830192],[6939579590240],[18515040608416],[697554123324]⟩,⟨[21595062203447040],[-773915431981472],[6933737878672],[18485929520168],[697554123324]⟩,⟨[21595111107666624],[-773916419945504],[6933243896656],[18486434729048],[697554123324]⟩,⟨[21594681837294720],[-773903819661808],[6933651806048],[18485749720240],[697554123324]⟩,⟨[21594730741514304],[-773904807625840],[6933157824032],[18486254929120],[697554123324]⟩]
theorem explicitQ_eq (u:Fin 16):pComparison ppCoeff AP Bpoly Pstar (maskSign u)=explicitQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem all_checks (u:Fin 16):let Q:=explicitQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 66 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 66) pRoots=true:=by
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
theorem bpoly_exact:evaluate Bpoly 0=73838692:=by rw [evaluate_zero];exact_mod_cast (show eval0 Bpoly=73838692 from by decide)
theorem pstar_eval:evaluate Pstar 0=gridResidual coeff vstar:=by
  rw [Pstar,eval_pR,coeff_eq]
  norm_num [evaluate,gridResidual,vstar,toTriple_tripleToGrid,win]
theorem pstar_exact:evaluate Pstar 0=42526:=by rw [evaluate_zero];exact_mod_cast (show eval0 Pstar=42526 from by decide)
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
theorem signed_grid (u:Fin 16)(x:SortedGrid 66)(out:∀i,x≠c i):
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
theorem chosen_ratio:∀x:SortedGrid 66,(∀i,x≠c i)→gridResidual coeff vstar*gridNormNumerator c x≤gridNormNumerator c vstar*gridResidual coeff x:=by
  apply ratio_from_signed_comparison coeff c vstar ppCoeff AP Bpoly Pstar 0 coeff_eq matrix_eq bpoly_eval pstar_eval
  · rw [←pstar_eval,pstar_exact];norm_num
  · intro σ x hx
    obtain ⟨u,rfl⟩:=maskSign_surj σ
    exact signed_grid u x hx
def w:Fin 4→ℝ:=fun i=>weights i/9447
def sharpK:ℝ:=498411171/3866
theorem sharp_stability:
    (∀q:Law (Ground 3 66),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) (basisMass c w)≤sharpK*(threeOpt 66-expect q coverage)) ∧
    ∃q:Law (Ground 3 66),IsPI q (fun _=>1/3)∧0<threeOpt 66-expect q coverage∧
        tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 66-expect q coverage):=by
  have H:=sharp_cramer_stability (by decide) coeff epos optimum c c_inj det_pos w
    (by intro i;fin_cases i <;> norm_num [w,weights])
    (by unfold w;rw [←sum_div,mass.mass_sum];norm_num)
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio
  dsimp only at H
  have E:coeff.e*(↑(66:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_stability
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite066
