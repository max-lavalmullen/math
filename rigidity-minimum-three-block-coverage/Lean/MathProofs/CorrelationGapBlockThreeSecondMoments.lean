import MathProofs.CorrelationGapBlockThreeSecondGrid
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSecondWeights
noncomputable section
set_option maxHeartbeats 1500000

def sum3 (x:Fin 3→ℝ):ℝ:=x 0+x 1+x 2
def sq3 (x:Fin 3→ℝ):ℝ:=(x 0)^2+(x 1)^2+(x 2)^2
def cross3 (x:Fin 3→ℝ):ℝ:=x 0*x 1+x 1*x 2+x 2*x 0
def disp3 (x:Fin 3→ℝ):ℝ:=sq3 x-cross3 x

theorem center_sum3 (r:Fin 3)(t a:ℝ)(v:Fin 4):
    sum3 (secondCenter r t a v)=![a-1,2,-t,0] v:=by
  fin_cases v <;> fin_cases r <;> simp [sum3,secondCenter,lowOffset,highOffset,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem center_disp3 (r:Fin 3)(t a:ℝ)(v:Fin 4):
    disp3 (secondCenter r t a v)=![a^2,0,eLow r*t^2,eHigh r*t^2] v:=by
  fin_cases v <;> fin_cases r <;>
    simp [disp3,sq3,cross3,secondCenter,lowOffset,highOffset,eLow,eHigh,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem sum3_square (x:Fin 3→ℝ):sum3 x^2=sq3 x+2*cross3 x:=by
  unfold sum3 sq3 cross3;ring

theorem secondMass_sum (r:Fin 3)(t a:ℝ):∑v,secondMass r t a v=1:=by
  simp [Fin.sum_univ_succ,secondMass]
  linarith only [second_weights_mass t a (eLow r) (eHigh r)]

theorem second_center_mean (r:Fin 3)(t a:ℝ):
    ∑v,secondMass r t a v*sum3 (secondCenter r t a v)=0:=by
  simp_rw [center_sum3]
  simp [Fin.sum_univ_succ,secondMass]
  linarith only [centered_sum_moment t a (eLow r) (eHigh r)]

theorem second_center_totalSq (r:Fin 3)(t a:ℝ)(hd:det t a (eLow r) (eHigh r)≠0):
    ∑v,secondMass r t a v*(sum3 (secondCenter r t a v))^2=2*t/3:=by
  simp_rw [center_sum3]
  simp [Fin.sum_univ_succ,secondMass]
  nlinarith only [centered_sum_square_moment t a (eLow r) (eHigh r) hd]

theorem second_center_disp (r:Fin 3)(t a:ℝ)(hd:det t a (eLow r) (eHigh r)≠0):
    ∑v,secondMass r t a v*disp3 (secondCenter r t a v)=2*t/3:=by
  simp_rw [center_disp3]
  simp [Fin.sum_univ_succ,secondMass]
  nlinarith only [dispersion_moment t a (eLow r) (eHigh r) hd]

theorem second_center_squares_cross (r:Fin 3)(t a:ℝ)(hd:det t a (eLow r) (eHigh r)≠0):
    (∑v,secondMass r t a v*sq3 (secondCenter r t a v))=2*t/3 ∧
      (∑v,secondMass r t a v*cross3 (secondCenter r t a v))=0:=by
  have E:=second_center_totalSq r t a hd
  simp_rw [sum3_square,mul_add,sum_add_distrib] at E
  have V:∑v,secondMass r t a v*(2*cross3 (secondCenter r t a v))=
      2*(∑v,secondMass r t a v*cross3 (secondCenter r t a v)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [V] at E
  have D:=second_center_disp r t a hd
  simp_rw [disp3,mul_sub,sum_sub_distrib] at D
  constructor <;> linarith only [E,D]

private theorem add11 : (1:Fin 3)+1=2:=by decide
private theorem add12 : (1:Fin 3)+2=0:=by decide
private theorem add21 : (2:Fin 3)+1=0:=by decide
private theorem add22 : (2:Fin 3)+2=1:=by decide

theorem cyclic_raw_first (x:Fin 3→ℝ)(w p:ℝ)(i:Fin 3):
    ∑j:Fin 3,(w/3)*(x (i+j)+p)=(w/3)*sum3 x+w*p:=by
  fin_cases i <;> simp [Fin.sum_univ_succ,sum3,add11,add12,add21,add22] <;> ring

theorem cyclic_raw_second (x:Fin 3→ℝ)(w p:ℝ)(i:Fin 3):
    ∑j:Fin 3,(w/3)*(x (i+j)+p)^2=(w/3)*sq3 x+(2*w*p/3)*sum3 x+w*p^2:=by
  fin_cases i <;> simp [Fin.sum_univ_succ,sum3,sq3,add11,add12,add21,add22] <;> ring

theorem cyclic_raw_cross (x:Fin 3→ℝ)(w p:ℝ)(i k:Fin 3)(hik:i≠k):
    ∑j:Fin 3,(w/3)*(x (i+j)+p)*(x (k+j)+p)=(w/3)*cross3 x+(2*w*p/3)*sum3 x+w*p^2:=by
  fin_cases i <;> fin_cases k
  all_goals first | contradiction | (simp [Fin.sum_univ_succ,cross3,sum3,add11,add12,add21,add22]; ring)

theorem second_weight_sum (r:Fin 3)(n:ℕ):∑v,secondWeight r n v=1:=by
  unfold secondWeight
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ]
  have H:=secondMass_sum r (secondT r n) (secondA r n)
  simp [Fin.sum_univ_succ] at H
  linarith only [H]

theorem secondWitness_PI_eventual (r:Fin 3):
    ∀ᶠ n in Filter.atTop,IsPI (secondWitness r n) (fun _=>1/3):=by
  filter_upwards [secondMass_nonneg_eventual r,Filter.eventually_gt_atTop (0:ℕ)] with n h hn
  obtain ⟨H,D⟩:=h
  let t:=secondT r n
  let a:=secondA r n
  let w:=secondMass r t a
  let x:=secondCenter r t a
  have M:∑v,w v=1:=secondMass_sum r t a
  have A:∑v,w v*sum3 (x v)=0:=second_center_mean r t a
  obtain ⟨B,C⟩:=second_center_squares_cross r t a D
  change (∑v,w v*sq3 (x v))=2*t/3 at B
  change (∑v,w v*cross3 (x v))=0 at C
  have hn':1<secondSize r n:=by unfold secondSize;omega
  have N:∀v:Fin 4×Fin 3,0≤secondWeight r n v:=by
    intro v
    unfold secondWeight
    exact div_nonneg (H v.1) (by norm_num)
  unfold secondWitness
  refine mixture_PI hn' (secondWeight r n) (secondSeed r n) (1/3) N (second_weight_sum r n) ?_ ?_ ?_
  · intro i
    simp_rw [secondSeed_occupancy r n hn]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑j:Fin 3,(w v/3)*(x v (i+j)+1/3))=1/3
    simp_rw [cyclic_raw_first,sum_add_distrib]
    have E:∑v,w v/3*sum3 (x v)=(1/3)*(∑v,w v*sum3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,←sum_mul,A,M]
    ring
  · intro i
    simp_rw [secondSeed_occupancy r n hn]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑j:Fin 3,(w v/3)*(x v (i+j)+1/3)^2)=_
    simp_rw [cyclic_raw_second,sum_add_distrib]
    have E:∑v,w v/3*sq3 (x v)=(1/3)*(∑v,w v*sq3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    have F:∑v,2*w v*(1/3)/3*sum3 (x v)=(2/9)*(∑v,w v*sum3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,F,←sum_mul,B,A,M]
    unfold t secondT
    ring
  · intro i j ij
    simp_rw [secondSeed_occupancy r n hn]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑k:Fin 3,(w v/3)*(x v (i+k)+1/3)*(x v (j+k)+1/3))=_
    simp_rw [cyclic_raw_cross _ _ _ i j ij,sum_add_distrib]
    have E:∑v,w v/3*cross3 (x v)=(1/3)*(∑v,w v*cross3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    have F:∑v,2*w v*(1/3)/3*sum3 (x v)=(2/9)*(∑v,w v*sum3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,F,←sum_mul,C,A,M]
    ring

#print axioms second_center_squares_cross
#print axioms secondWitness_PI_eventual
end
end MathProofs.CorrelationGapBlock
