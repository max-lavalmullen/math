import MathProofs.CorrelationGapBlockThreeSecondMoments
import MathProofs.CorrelationGapBlockThreeSecondUpper
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
open MathProofs.CorrelationGapBlockThreeSecondWeights
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def p3 (x:Fin 3→ℝ):ℝ:=P (x 0) (x 1) (x 2)
def q3 (x:Fin 3→ℝ):ℝ:=Q (x 0) (x 1) (x 2)
def product3 (x:Fin 3→ℝ):ℝ:=x 0*x 1*x 2

theorem p3_scale (t:ℝ)(x:Fin 3→ℝ):p3 (fun i=>t*x i)=t^2*q3 x-t^3*product3 x:=by
  unfold p3 q3 product3 P Q
  ring

theorem p3_rare (a:ℝ):p3 ![a-1/3,-1/3,-1/3]=(49/324)*(a-6/7)^2:=by
  simp [p3,P,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  ring

theorem p3_rare_alt (a:ℝ):p3 ![-1/3+a,-1/3,-1/3]=(49/324)*(a-6/7)^2:=by
  simp [p3,P,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  ring

theorem p3_full:p3 ![2/3,2/3,2/3]=0:=by
  simp [p3,P,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  <;> norm_num

private theorem add11 : (1:Fin 3)+1=2:=by decide
private theorem add12 : (1:Fin 3)+2=0:=by decide
private theorem add21 : (2:Fin 3)+1=0:=by decide
private theorem add22 : (2:Fin 3)+2=1:=by decide

theorem p3_cyclic (x:Fin 3→ℝ)(j:Fin 3):p3 (fun i=>x (i+j))=p3 x:=by
  fin_cases j <;> simp [p3,P,add11,add12,add21,add22] <;> ring

def secondLoss (r:Fin 3)(n:ℕ):ℝ:=
  (1/(secondT r n)^2)*∑v,secondMass r (secondT r n) (secondA r n) v*
      p3 (secondCenter r (secondT r n) (secondA r n) v)

theorem secondLoss_expr (r:Fin 3)(n:ℕ)(hn:0<n):
    secondLoss r n=
      secondT r n*alpha (secondT r n) (secondA r n) (eLow r) (eHigh r)*
        ((49/324)*(secondA r n-6/7)^2/(secondT r n)^2)+
      central (secondT r n) (secondA r n) (eLow r) (eHigh r)*
        (q3 (lowOffset r)-secondT r n*product3 (lowOffset r))+
      centralHigh (secondT r n) (secondA r n) (eLow r) (eHigh r)*
        (q3 (highOffset r)-secondT r n*product3 (highOffset r)):=by
  have H:secondT r n≠0:=(second_t_pos r n hn).ne'
  let t:=secondT r n
  let a:=secondA r n
  have E:∀v:Fin 4,p3 (secondCenter r t a v)=
      ![(49/324)*(a-6/7)^2,0,t^2*q3 (lowOffset r)-t^3*product3 (lowOffset r),
        t^2*q3 (highOffset r)-t^3*product3 (highOffset r)] v:=by
    intro v
    fin_cases v
    · exact p3_rare a
    · exact p3_full
    · exact p3_scale t (lowOffset r)
    · exact p3_scale t (highOffset r)
  unfold secondLoss
  change (1/t^2)*(∑v,secondMass r t a v*p3 (secondCenter r t a v))=_
  simp_rw [E]
  simp [Fin.sum_univ_succ,secondMass]
  have Ht:t≠0:=H
  field_simp [Ht,H]
  unfold t a
  ring

theorem secondLoss_expect (r:Fin 3)(n:ℕ)(hn:0<n):
    secondLoss r n=(1/(secondT r n)^2)*
      expect (secondWitness r n) (fun S=>P (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2)):=by
  unfold secondWitness
  rw [mixture_expect]
  have E:∀v:Fin 4×Fin 3,expect (orbitLaw (secondSeed r n v))
      (fun S=>P (centeredOcc S 0) (centeredOcc S 1) (centeredOcc S 2))=
      p3 (secondCenter r (secondT r n) (secondA r n) v.1):=by
    intro v
    rw [orbit_expect_const]
    · have C:∀i,centeredOcc (secondSeed r n v) i=
          secondCenter r (secondT r n) (secondA r n) v.1 (i+v.2):=by
        intro i
        unfold centeredOcc
        rw [secondSeed_occupancy r n hn v i]
        ring
      simp_rw [C]
      exact p3_cyclic _ _
    · intro σ
      unfold centeredOcc
      simp_rw [occupancy_relabel]
  simp_rw [E]
  unfold secondLoss secondWeight
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro v _
  simp [Fin.sum_univ_succ]
  ring

theorem secondLoss_deficit (r:Fin 3):
    ∀ᶠ n in atTop,secondLoss r n=
      (secondSize r n:ℝ)^2*(19/27+49/(486*(secondSize r n:ℝ))-expect (secondWitness r n) coverage):=by
  filter_upwards [secondWitness_PI_eventual r,eventually_gt_atTop (0:ℕ)] with n h hn
  rw [secondLoss_expect r n hn,expect_P_centered (secondSize_pos r n hn) _ h]
  have L:(secondSize r n:ℝ)≠0:=by exact_mod_cast (secondSize_pos r n hn).ne'
  unfold secondT
  field_simp [L]

theorem rare_scaled_tendsto (r:Fin 3):
    Tendsto (fun n=>secondT r n*alpha (secondT r n) (secondA r n) (eLow r) (eHigh r)*
      ((49/324)*(secondA r n-6/7)^2/(secondT r n)^2)) atTop (𝓝 0):=by
  obtain ⟨A,_,_,_⟩:=weights_tendsto (secondT r) (secondA r) (secondT_tendsto r) (secondA_tendsto r) (eLow r) (eHigh r)
  have W:Tendsto (fun n=>secondT r n*alpha (secondT r n) (secondA r n) (eLow r) (eHigh r)) atTop (𝓝 0):=by
    simpa using (secondT_tendsto r).mul A
  have U:Tendsto (fun n=>secondT r n*alpha (secondT r n) (secondA r n) (eLow r) (eHigh r)*(49/324)) atTop (𝓝 0):=by
    simpa using W.mul_const (49/324:ℝ)
  have pos:=eventual_positive_weights (secondT r) (secondA r) (secondT_tendsto r) (secondA_tendsto r) (eLow r) (eHigh r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
  · filter_upwards [eventually_gt_atTop (0:ℕ),pos] with n hn h
    exact mul_nonneg (mul_nonneg (second_t_pos r n hn).le h.1.le) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ),pos] with n hn h
    have T:=second_t_pos r n hn
    have G:=second_rounding r n hn
    have G2:(secondA r n-6/7)^2≤(secondT r n)^2:=by
      have K:=mul_nonneg (sub_nonneg.mpr (abs_le.mp G).2) (by linarith only [(abs_le.mp G).1] :0≤secondT r n+(secondA r n-6/7))
      nlinarith only [K]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg T.le h.1.le)
    apply (div_le_iff₀ (sq_pos_of_pos T)).2
    exact mul_le_mul_of_nonneg_left G2 (by norm_num)

theorem second_bulk_value (r:Fin 3):
    (7/36)*q3 (lowOffset r)+(29/36)*q3 (highOffset r)=residueCorrection r.val:=by
  fin_cases r <;> simp [q3,Q,lowOffset,highOffset,residueCorrection,residueSlope,residueIntercept,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num

theorem secondLoss_tendsto (r:Fin 3):Tendsto (secondLoss r) atTop (𝓝 (residueCorrection r.val)):=by
  obtain ⟨_,_,C,D⟩:=weights_tendsto (secondT r) (secondA r) (secondT_tendsto r) (secondA_tendsto r) (eLow r) (eHigh r)
  have T:=secondT_tendsto r
  have U:Tendsto (fun n=>q3 (lowOffset r)-secondT r n*product3 (lowOffset r)) atTop (𝓝 (q3 (lowOffset r))):=by
    simpa using (tendsto_const_nhds.sub (T.mul_const (product3 (lowOffset r))) :
      Tendsto (fun n=>q3 (lowOffset r)-secondT r n*product3 (lowOffset r)) atTop (𝓝 (q3 (lowOffset r)-0*product3 (lowOffset r))))
  have V:Tendsto (fun n=>q3 (highOffset r)-secondT r n*product3 (highOffset r)) atTop (𝓝 (q3 (highOffset r))):=by
    simpa using (tendsto_const_nhds.sub (T.mul_const (product3 (highOffset r))) :
      Tendsto (fun n=>q3 (highOffset r)-secondT r n*product3 (highOffset r)) atTop (𝓝 (q3 (highOffset r)-0*product3 (highOffset r))))
  have H:=((rare_scaled_tendsto r).add (C.mul U)).add (D.mul V)
  rw [zero_add,second_bulk_value r] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (secondLoss_expr r n hn).symm

#print axioms secondLoss_deficit
#print axioms secondLoss_tendsto
end
end MathProofs.CorrelationGapBlock
