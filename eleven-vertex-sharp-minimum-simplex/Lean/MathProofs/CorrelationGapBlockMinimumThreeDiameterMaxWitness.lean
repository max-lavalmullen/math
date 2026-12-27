import MathProofs.CorrelationGapBlockMinimumThreeGlobalRigidityCore
import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitnessCore
import MathProofs.CorrelationGapBlockMinimumRigidityDistance
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterMax
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 600000
def rr:Fin 7 → Triple:=![(0,0,1),(0,0,2),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,2,2)]
def cc (i:Fin 7):SortedGrid 3:=tripleToGrid (rr i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem cc_inj:Function.Injective cc:=by
  intro i j E
  have H:=congrArg toTriple E
  simp only [cc,toTriple_tripleToGrid] at H
  exact (show Function.Injective rr by decide +kernel) H

def wP:Fin 7 → ℝ:=![1/4,0,1/2,0,0,0,1/4]
def wQ (t:ℝ):Fin 7 → ℝ:=![1/4+t/12,(1-t)/6,0,t/6,(1-t)/12,1/2,0]
def P:SortedGrid 3 → ℝ:=massN cc wP
def Q (t:ℝ):SortedGrid 3 → ℝ:=massN cc (wQ t)

theorem pn:∀x,0 ≤ P x:=massN_nonneg _ _ (by intro i;fin_cases i <;> norm_num [wP])
theorem qn (t:ℝ)(lo:0 ≤ t)(hi:t ≤ 1):∀x,0 ≤ Q t x:=by
  apply massN_nonneg
  intro i
  fin_cases i <;> norm_num [wQ] <;> linarith
theorem pm:GridMoments P:=by
  intro i;unfold P;rw [massN_weighted_sum]
  fin_cases i <;> norm_num [cc,rr,wP,gridFeature,momentVector,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem qm (t:ℝ):GridMoments (Q t):=by
  intro i;unfold Q;rw [massN_weighted_sum]
  fin_cases i <;> norm_num [cc,rr,wQ,gridFeature,momentVector,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> ring
theorem pp:(∑x,P x*gridProd x)=1:=by
  unfold P;rw [massN_weighted_sum]
  norm_num [cc,rr,wP,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem qp (t:ℝ):(∑x,Q t x*gridProd x)=1:=by
  unfold Q;rw [massN_weighted_sum]
  norm_num [cc,rr,wQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem pair_distance (t:ℝ)(lo:0 ≤ t)(hi:t ≤ 1):tvDistance P (Q t)=3/4:=by
  rw [P,Q,massN_tv cc cc_inj]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (|(1/4:ℝ)-(1/4+t/12)|+(|0-(1-t)/6|+(|(1/2:ℝ)-0|+(|0-t/6|+(|0-(1-t)/12|+(|0-(1/2:ℝ)|+(|(1/4:ℝ)-0|+0)))))))/2=3/4
  rw [abs_of_nonpos (by linarith: (1/4:ℝ)-(1/4+t/12) ≤ 0),
      abs_of_nonpos (by linarith:(0:ℝ)-(1-t)/6 ≤ 0),
      abs_of_nonpos (by linarith:(0:ℝ)-t/6 ≤ 0),
      abs_of_nonpos (by linarith:(0:ℝ)-(1-t)/12 ≤ 0)]
  norm_num [abs_of_nonpos (by norm_num:(0:ℝ)-1/2 ≤ 0),abs_of_nonneg (by norm_num:(1/2:ℝ)-0 ≥ 0),abs_of_nonneg (by norm_num:(1/4:ℝ)-0 ≥ 0)]
  ring_nf
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/2),abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/4)]
  norm_num

theorem outside (i:Fin 7)(j:Fin 5):cc i ≠ pt j:=by
  intro E
  have H:=congrArg toTriple E
  fin_cases i <;> fin_cases j <;> norm_num [cc,rr,pt,FiniteMinimum3.point,FiniteMinimum3.roots,toTriple_tripleToGrid] at H

/-- All the displayed laws have distance one to every minimizing law.
The conclusion follows from disjoint supports, not an assumed upper envelope. -/
theorem sharp_disjoint (w:Fin 7 → ℝ)(mom:GridMoments (massN cc w))(wn:∀i,0 ≤ w i)
    (u:ℝ)(lo:0 ≤ u)(hi:u ≤ 1/6):
    tvDistance (massN cc w) (massN pt (weight u))=1:=by
  have I:(∑i,w i)=1:=by
    have H:=mom 0
    rw [massN_weighted_sum] at H
    simpa [gridFeature,momentVector] using H
  have W:(∑i,weight u i)=1:=by
    norm_num [weight,FiniteMinimum3.weight,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> ring
  have QN:∀j,0 ≤ weight u j:=by
    intro j;fin_cases j <;> norm_num [weight,FiniteMinimum3.weight] <;> linarith
  have Pn:=massN_nonneg cc w wn
  have Qn:=massN_nonneg pt (weight u) QN
  have E (x:SortedGrid 3):|massN cc w x-massN pt (weight u) x|=massN cc w x+massN pt (weight u) x:=by
    by_cases H:∃i,x=cc i
    · obtain ⟨i,rfl⟩:=H
      rw [massN_outside pt (weight u) (cc i) (outside i)]
      simp [abs_of_nonneg (Pn (cc i))]
    · rw [massN_outside cc w x (fun i E=>H ⟨i,E⟩)]
      simp [abs_of_nonneg (Qn x)]
  unfold tvDistance
  simp_rw [E,sum_add_distrib]
  have A:∑x,massN cc w x=1:=by simpa using massN_weighted_sum cc w (fun _=>1) |>.trans (by simpa using I)
  have B:∑x,massN pt (weight u) x=1:=by simpa using massN_weighted_sum pt (weight u) (fun _=>1) |>.trans (by simpa using W)
  rw [A,B]
  norm_num

theorem actual_witnesses (t:ℝ)(lo:0 ≤ t)(hi:t ≤ 1):
    ∃p q:Law (Ground 3 3),IsPI p (fun _=>1/3)∧IsPI q (fun _=>1/3)∧
      gridProb p=P∧gridProb q=Q t∧
      (∀u:ℝ,0 ≤ u → u ≤ 1/6 → tvDistance (gridProb p) (massN pt (weight u))=1∧tvDistance (gridProb q) (massN pt (weight u))=1)∧
      tvDistance (gridProb p) (gridProb q)=3/4:=by
  obtain ⟨p,hp,E⟩:=gridMoments_realize (by decide) P pn pm
  obtain ⟨q,hq,F⟩:=gridMoments_realize (by decide) (Q t) (qn t lo hi) (qm t)
  refine ⟨p,q,hp,hq,E,F,?_,?_⟩
  · intro u ul uh
    rw [E,F]
    exact ⟨sharp_disjoint wP pm (by intro i;fin_cases i <;> norm_num [wP]) u ul uh,
      sharp_disjoint (wQ t) (qm t) (by intro i;fin_cases i <;> norm_num [wQ] <;> linarith) u ul uh⟩
  · rw [E,F];exact pair_distance t lo hi
/-- The entire displayed family lies in the same fixed-gap sharp fiber,
with gap 2/3, and achieves pairwise distance 3/4 from P. -/
theorem actual_sharp_at_max (t:ℝ)(lo:0 ≤ t)(hi:t ≤ 1):
    ∃p q:Law (Ground 3 3),IsPI p (fun _=>1/3)∧IsPI q (fun _=>1/3)∧
      gridProb p=P∧gridProb q=Q t∧
      (∑x,gridProb p x*gridProd x)=1∧(∑x,gridProb q x*gridProd x)=1∧
      (∀u:ℝ,0 ≤ u → u ≤ 1/6 → tvDistance (gridProb p) (massN pt (weight u))=1∧tvDistance (gridProb q) (massN pt (weight u))=1)∧
      tvDistance (gridProb p) (gridProb q)=3/4:=by
  obtain ⟨p,q,hp,hq,E,F,H,D⟩:=actual_witnesses t lo hi
  refine ⟨p,q,hp,hq,E,F,?_,?_,H,D⟩
  · rw [E];exact pp
  · rw [F];exact qp t

#print axioms actual_sharp_at_max
#print axioms pair_distance
#print axioms sharp_disjoint
#print axioms actual_witnesses
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterMax
