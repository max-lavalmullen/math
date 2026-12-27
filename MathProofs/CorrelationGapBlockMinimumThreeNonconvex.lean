import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitnessCore
import MathProofs.CorrelationGapBlockMinimumRigidityDistance
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.Nonconvex
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def rr:Fin 9→Triple:=![((0, 0, 0)),((0, 0, 1)),((0, 0, 3)),((0, 1, 1)),((0, 1, 2)),((0, 2, 2)),((0, 2, 3)),((0, 3, 3)),((1, 1, 1))]

def cc (i:Fin 9):SortedGrid 3:=tripleToGrid (rr i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem cc_inj:Function.Injective cc:=by
  intro i j E
  have H:=congrArg toTriple E
  simp only [cc,toTriple_tripleToGrid] at H
  exact (show Function.Injective rr by decide +kernel) H

def ww (t:ℝ):Fin 9→ℝ:=![1/6-t,0,0,3*t,0,1/2-3*t,0,t,1/3]
theorem embedded (t:ℝ):massN pt (weight t)=massN cc (ww t):=by
  funext x
  have H0:pt 0=cc 0:=rfl
  have H1:pt 1=cc 3:=rfl
  have H2:pt 2=cc 5:=rfl
  have H3:pt 3=cc 7:=rfl
  have H4:pt 4=cc 8:=rfl
  unfold massN
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (1/6-t)*pointMass (pt 0) x+((3*t)*pointMass (pt 1) x+((1/2-3*t)*pointMass (pt 2) x+(t*pointMass (pt 3) x+((1/3)*pointMass (pt 4) x+0)))) = (1/6-t)*pointMass (cc 0) x+(0*pointMass (cc 1) x+(0*pointMass (cc 2) x+(3*t*pointMass (cc 3) x+(0*pointMass (cc 4) x+((1/2-3*t)*pointMass (cc 5) x+(0*pointMass (cc 6) x+(t*pointMass (cc 7) x+((1/3)*pointMass (cc 8) x+0))))))))
  rw [H0,H1,H2,H3,H4]
  ring


def wP:Fin 9→ℝ:=![(1/24),(1/8),(0),(1/8),(0),(0),(1/4),(0),(11/24)]
def P:SortedGrid 3→ℝ:=massN cc wP
theorem nnP:∀x,0≤ P x:=massN_nonneg _ _ (by intro i;fin_cases i <;> norm_num [wP])
theorem momP:GridMoments P:=by
  intro i
  unfold P
  rw [massN_weighted_sum]
  fin_cases i <;> norm_num [cc,rr,wP,gridFeature,momentVector,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem prodP:(∑x,P x*gridProd x)=(11/24:ℝ):=by
  unfold P
  rw [massN_weighted_sum]
  norm_num [cc,rr,wP,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem distanceP:
    tvDistance P (massN pt (weight (1/24:ℝ)))=(1/2:ℝ):=by
  rw [embedded,P,massN_tv cc cc_inj]
  norm_num [wP,ww,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> norm_num [abs_div]


theorem lowerP (t:ℝ):1/2≤ tvDistance P (massN pt (weight t)):=by
  rw [embedded,P,massN_tv cc cc_inj]

  have H0:=neg_le_abs ((1/24:ℝ)-(1/6-t))

  have H1:=le_abs_self ((1/8:ℝ)-(0))

  have H2:=le_abs_self ((0:ℝ)-(0))

  have H3:=neg_le_abs ((1/8:ℝ)-(3*t))

  have H4:=le_abs_self ((0:ℝ)-(0))

  have H5:=neg_le_abs ((0:ℝ)-(1/2-3*t))

  have H6:=le_abs_self ((1/4:ℝ)-(0))

  have H7:=neg_le_abs ((0:ℝ)-(t))

  have H8:=le_abs_self ((11/24:ℝ)-(1/3))

  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (1/2:ℝ)≤ (|((1/24:ℝ)-(1/6-t))|+(|((1/8:ℝ)-(0))|+(|((0:ℝ)-(0))|+(|((1/8:ℝ)-(3*t))|+(|((0:ℝ)-(0))|+(|((0:ℝ)-(1/2-3*t))|+(|((1/4:ℝ)-(0))|+(|((0:ℝ)-(t))|+(|((11/24:ℝ)-(1/3))|+0)))))))))/2
  have E := add_le_add H0 (add_le_add H1 (add_le_add H2 (add_le_add H3 (add_le_add H4 (add_le_add H5 (add_le_add H6 (add_le_add H7 (add_le_add H8 (le_refl (0:ℝ))))))))))
  refine le_trans (show (1/2:ℝ)≤ ((-((1/24:ℝ)-(1/6-t)))+(((1/8:ℝ)-(0))+(((0:ℝ)-(0))+((-((1/8:ℝ)-(3*t)))+(((0:ℝ)-(0))+((-((0:ℝ)-(1/2-3*t)))+(((1/4:ℝ)-(0))+((-((0:ℝ)-(t)))+(((11/24:ℝ)-(1/3))+0)))))))))/2 by ring_nf; norm_num) (div_le_div_of_nonneg_right E (by norm_num))

def wQ:Fin 9→ℝ:=![(1/9),(0),(1/144),(0),(5/16),(0),(0),(1/9),(11/24)]
def Q:SortedGrid 3→ℝ:=massN cc wQ
theorem nnQ:∀x,0≤ Q x:=massN_nonneg _ _ (by intro i;fin_cases i <;> norm_num [wQ])
theorem momQ:GridMoments Q:=by
  intro i
  unfold Q
  rw [massN_weighted_sum]
  fin_cases i <;> norm_num [cc,rr,wQ,gridFeature,momentVector,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem prodQ:(∑x,Q x*gridProd x)=(11/24:ℝ):=by
  unfold Q
  rw [massN_weighted_sum]
  norm_num [cc,rr,wQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem distanceQ:
    tvDistance Q (massN pt (weight (1/18:ℝ)))=(1/2:ℝ):=by
  rw [embedded,Q,massN_tv cc cc_inj]
  norm_num [wQ,ww,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> norm_num [abs_div]


theorem lowerQ (t:ℝ):1/2≤ tvDistance Q (massN pt (weight t)):=by
  rw [embedded,Q,massN_tv cc cc_inj]

  have H0:=le_abs_self ((1/9:ℝ)-(1/6-t))

  have H1:=le_abs_self ((0:ℝ)-(0))

  have H2:=le_abs_self ((1/144:ℝ)-(0))

  have H3:=neg_le_abs ((0:ℝ)-(3*t))

  have H4:=le_abs_self ((5/16:ℝ)-(0))

  have H5:=neg_le_abs ((0:ℝ)-(1/2-3*t))

  have H6:=le_abs_self ((0:ℝ)-(0))

  have H7:=le_abs_self ((1/9:ℝ)-(t))

  have H8:=le_abs_self ((11/24:ℝ)-(1/3))

  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (1/2:ℝ)≤ (|((1/9:ℝ)-(1/6-t))|+(|((0:ℝ)-(0))|+(|((1/144:ℝ)-(0))|+(|((0:ℝ)-(3*t))|+(|((5/16:ℝ)-(0))|+(|((0:ℝ)-(1/2-3*t))|+(|((0:ℝ)-(0))|+(|((1/9:ℝ)-(t))|+(|((11/24:ℝ)-(1/3))|+0)))))))))/2
  have E := add_le_add H0 (add_le_add H1 (add_le_add H2 (add_le_add H3 (add_le_add H4 (add_le_add H5 (add_le_add H6 (add_le_add H7 (add_le_add H8 (le_refl (0:ℝ))))))))))
  refine le_trans (show (1/2:ℝ)≤ (((1/9:ℝ)-(1/6-t))+(((0:ℝ)-(0))+(((1/144:ℝ)-(0))+((-((0:ℝ)-(3*t)))+(((5/16:ℝ)-(0))+((-((0:ℝ)-(1/2-3*t)))+(((0:ℝ)-(0))+(((1/9:ℝ)-(t))+(((11/24:ℝ)-(1/3))+0)))))))))/2 by ring_nf; norm_num) (div_le_div_of_nonneg_right E (by norm_num))

def wR:Fin 9→ℝ:=![(11/144),(1/16),(1/288),(1/16),(5/32),(0),(1/8),(1/18),(11/24)]
def R:SortedGrid 3→ℝ:=massN cc wR
theorem nnR:∀x,0≤ R x:=massN_nonneg _ _ (by intro i;fin_cases i <;> norm_num [wR])
theorem momR:GridMoments R:=by
  intro i
  unfold R
  rw [massN_weighted_sum]
  fin_cases i <;> norm_num [cc,rr,wR,gridFeature,momentVector,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem prodR:(∑x,R x*gridProd x)=(11/24:ℝ):=by
  unfold R
  rw [massN_weighted_sum]
  norm_num [cc,rr,wR,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem distanceR:
    tvDistance R (massN pt (weight (1/18:ℝ)))=(17/36:ℝ):=by
  rw [embedded,R,massN_tv cc cc_inj]
  norm_num [wR,ww,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> norm_num [abs_div]


theorem midpoint: R=fun x=>(P x+Q x)/2:=by
  funext x
  unfold R P Q massN
  norm_num [wR,wP,wQ,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> ring

/-- Two optimal laws at the very same gap have a strictly suboptimal midpoint. -/
theorem nonconvex_same_gap:
    ∃p q:SortedGrid 3→ℝ,(∀x,0≤ p x)∧(∀x,0≤ q x)∧GridMoments p∧GridMoments q∧
      (∑x,p x*gridProd x)=11/24∧(∑x,q x*gridProd x)=11/24∧
      (∀t:ℝ,0≤ t→t≤ 1/6→1/2≤ tvDistance p (massN pt (weight t)))∧
      (∀t:ℝ,0≤ t→t≤ 1/6→1/2≤ tvDistance q (massN pt (weight t)))∧
      (∃t:ℝ,0≤ t∧t≤ 1/6∧tvDistance p (massN pt (weight t))=1/2)∧
      (∃t:ℝ,0≤ t∧t≤ 1/6∧tvDistance q (massN pt (weight t))=1/2)∧
      (∃t:ℝ,0≤ t∧t≤ 1/6∧tvDistance (fun x=>(p x+q x)/2) (massN pt (weight t))=17/36):=by
  refine ⟨P,Q,nnP,nnQ,momP,momQ,prodP,prodQ,fun t _ _=>lowerP t,fun t _ _=>lowerQ t,
    ⟨1/24,by norm_num,by norm_num,distanceP⟩,⟨1/18,by norm_num,by norm_num,distanceQ⟩,
    ⟨1/18,by norm_num,by norm_num,?_⟩⟩
  rw [←midpoint]
  exact distanceR
#print axioms nonconvex_same_gap
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.Nonconvex
