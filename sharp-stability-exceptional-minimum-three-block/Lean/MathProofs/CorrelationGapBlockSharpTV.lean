import MathProofs.CorrelationGapBlockCountClassification
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {T:Type*}[Fintype T][DecidableEq T]

def pointMass (v:T)(x:T):ℝ:=if x=v then 1 else 0
def basisMass (c:Fin 4→T)(w:Fin 4→ℝ)(x:T):ℝ:=∑i,w i*pointMass (c i) x
def basisCoord (i:Fin 4)(j:Fin 4):ℝ:=if j=i then 1 else 0
def direction (c:Fin 4→T)(α:T→Fin 4→ℝ)(v x:T):ℝ:=
  pointMass v x-basisMass c (α v) x
def tvDistance (p q:T→ℝ):ℝ:=(∑x,|p x-q x|)/2
theorem pointMass_sum (v:T):∑x,pointMass v x=1:=by simp [pointMass]
theorem pointMass_sum_mul (v:T)(f:T→ℝ):∑x,pointMass v x*f x=f v:=by simp [pointMass]
theorem basisMass_sum (c:Fin 4→T)(w:Fin 4→ℝ):∑x,basisMass c w x=∑i,w i:=by
  unfold basisMass
  rw [sum_comm]
  simp_rw [←mul_sum,pointMass_sum,mul_one]
theorem basisMass_eval (c:Fin 4→T)(inj:Function.Injective c)(w:Fin 4→ℝ)(j:Fin 4):
    basisMass c w (c j)=w j:=by
  unfold basisMass pointMass
  have E:∀i,c j=c i↔j=i:=fun i=>inj.eq_iff
  simp_rw [E]
  simp
theorem basisMass_outside (c:Fin 4→T)(w:Fin 4→ℝ)(x:T)(H:∀i,x≠c i):basisMass c w x=0:=by
  simp [basisMass,pointMass,H]
theorem basisMass_abs_pointwise (c:Fin 4→T)(inj:Function.Injective c)(w:Fin 4→ℝ)(x:T):
    |basisMass c w x|=basisMass c (fun i=>|w i|) x:=by
  by_cases H:∃j,x=c j
  · obtain ⟨j,rfl⟩:=H;rw [basisMass_eval c inj w,basisMass_eval c inj]
  · have K:∀j,x≠c j:=by intro j E;exact H ⟨j,E⟩
    rw [basisMass_outside c w x K,basisMass_outside c _ x K,abs_zero]
theorem direction_basis_zero (c:Fin 4→T)(α:T→Fin 4→ℝ)(A:∀i,α (c i)=basisCoord i)(i:Fin 4)(x:T):
    direction c α (c i) x=0:=by
  unfold direction
  rw [A i]
  simp [basisMass,basisCoord]
theorem direction_norm_outside (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)(v:T)
    (H:∀i,v≠c i):∑x,|direction c α v x|=1+∑i,|α v i|:=by
  have E:∀x,|direction c α v x|=pointMass v x+basisMass c (fun i=>|α v i|) x:=by
    intro x
    by_cases K:x=v
    · subst x
      simp [direction,pointMass,basisMass_outside c (α v) v H,basisMass_outside c (fun i=>|α v i|) v H]
    · have P:pointMass v x=0:=by simp [pointMass,K]
      rw [P,zero_add]
      unfold direction;rw [P,zero_sub,abs_neg,basisMass_abs_pointwise c inj]
  simp_rw [E]
  rw [sum_add_distrib,pointMass_sum,basisMass_sum]
theorem direction_reconstruct (c:Fin 4→T)(α:T→Fin 4→ℝ)(p:T→ℝ)(w:Fin 4→ℝ)
    (H:∀i,w i = ∑v,p v*α v i)(x:T):
    p x-basisMass c w x=∑v,p v*direction c α v x:=by
  unfold direction
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  have A:∑v,p v*pointMass v x=p x:=by simp [pointMass]
  rw [A]
  congr 1
  unfold basisMass
  simp_rw [H,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro v _
  ring
theorem tv_cost_bound (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)(cost:T→ℝ)(K:ℝ)
    (H:∀i,w i = ∑v,p v*α v i)(pn:∀v,0 ≤ p v)
    (A:∀i,α (c i)=basisCoord i)(Z:∀i,cost (c i)=0)
    (B:∀v,(∀i,v≠c i)→(1+∑i,|α v i|)/2≤K*cost v):
    tvDistance p (basisMass c w) ≤ K*(∑v,p v*cost v):=by
  unfold tvDistance
  simp_rw [direction_reconstruct c α p w H]
  have D:∑x,|∑v,p v*direction c α v x|≤∑x,∑v,p v*|direction c α v x|:=by
    apply sum_le_sum
    intro x _
    simpa [abs_mul,abs_of_nonneg (pn _)] using (Finset.abs_sum_le_sum_abs (fun v:T=>p v*direction c α v x) Finset.univ)
  rw [sum_comm] at D
  simp_rw [←mul_sum] at D
  have E:∑v,p v*(∑x,|direction c α v x|) ≤ ∑v,p v*(2*K*cost v):=by
    apply sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (pn v)
    by_cases H:∃i,v=c i
    · obtain ⟨i,rfl⟩:=H
      simp [direction_basis_zero c α A,Z]
    · have H':∀i,v≠c i:=by intro i E;exact H ⟨i,E⟩
      rw [direction_norm_outside c inj α v H']
      linarith only [B v H']
  have F:∑v,p v*(2*K*cost v)=2*(K*(∑v,p v*cost v)):=by
    rw [←mul_assoc,mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  linarith only [D,E,F]
#print axioms tv_cost_bound
theorem basisMass_weighted_sum (c:Fin 4→T)(w:Fin 4→ℝ)(f:T→ℝ):
    ∑x,basisMass c w x*f x=∑i,w i*f (c i):=by
  unfold basisMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc,←mul_sum,pointMass_sum_mul]
def perturbMass (c:Fin 4→T)(w:Fin 4→ℝ)(α:T→Fin 4→ℝ)(v:T)(t:ℝ)(x:T):ℝ:=
  basisMass c (fun i=>w i-t*α v i) x+t*pointMass v x
theorem perturb_diff (c:Fin 4→T)(w:Fin 4→ℝ)(α:T→Fin 4→ℝ)(v:T)(t:ℝ)(x:T):
    perturbMass c w α v t x-basisMass c w x=t*direction c α v x:=by
  unfold perturbMass direction basisMass
  simp_rw [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
  ring
theorem perturb_weighted_sum (c:Fin 4→T)(w:Fin 4→ℝ)(α:T→Fin 4→ℝ)(v:T)(t:ℝ)(f:T→ℝ):
    ∑x,perturbMass c w α v t x*f x=
      (∑i,(w i-t*α v i)*f (c i))+t*f v:=by
  unfold perturbMass
  simp_rw [add_mul,sum_add_distrib,basisMass_weighted_sum,mul_assoc,←mul_sum,pointMass_sum_mul]
theorem perturb_tv (c:Fin 4→T)(inj:Function.Injective c)(w:Fin 4→ℝ)(α:T→Fin 4→ℝ)(v:T)
    (out:∀i,v≠c i)(t:ℝ)(ht:0 ≤ t):
    tvDistance (perturbMass c w α v t) (basisMass c w)=t*(1+∑i,|α v i|)/2:=by
  unfold tvDistance
  simp_rw [perturb_diff,abs_mul,abs_of_nonneg ht,←mul_sum,direction_norm_outside c inj α v out]
theorem sharp_direction_attained (c:Fin 4→T)(inj:Function.Injective c)(w:Fin 4→ℝ)
    (α:T→Fin 4→ℝ)(v:T)(cost:T→ℝ)(out:∀i,v≠c i)
    (wp:∀i,0 < w i)(wm:∑i,w i=1)(am:∑i,α v i=1)
    (A:∀i,α (c i)=basisCoord i)(Z:∀i,cost (c i)=0):
    ∃t:ℝ,0 < t∧
    (∀x,0 ≤ perturbMass c w α v t x)∧
    (∑x,perturbMass c w α v t x)=1∧
    (∀i,∑x,perturbMass c w α v t x*α x i=w i)∧
    (∑x,perturbMass c w α v t x*cost x)=t*cost v∧
    tvDistance (perturbMass c w α v t) (basisMass c w)=t*(1+∑i,|α v i|)/2:=by
  let f:Fin 4→ℝ:=fun i=>w i/(1+|α v i|)
  have fp:∀i,0 < f i:=by intro i;unfold f;exact div_pos (wp i) (by positivity)
  obtain ⟨j,_,hj⟩:=Finset.exists_min_image (Finset.univ:Finset (Fin 4)) f Finset.univ_nonempty
  let t:=f j
  have P:0 < t:=fp j
  have Q:∀i,0≤w i-t*α v i:=by
    intro i
    have H:t ≤ f i:=hj i (mem_univ i)
    unfold f at H
    have B:0 < 1+|α v i|:=by positivity
    have E: t*(1+|α v i|) ≤ w i:=(le_div_iff₀ B).mp H
    have F:=mul_nonneg (le_of_lt P) (sub_nonneg.mpr (le_abs_self (α v i)))
    linarith only [E,F,P]
  refine ⟨t,P,?_,?_,?_,?_,perturb_tv c inj w α v out t (le_of_lt P)⟩
  · intro x
    unfold perturbMass
    apply add_nonneg
    · unfold basisMass
      exact sum_nonneg (fun i _=>mul_nonneg (Q i) (by unfold pointMass;split_ifs <;> norm_num))
    · exact mul_nonneg (le_of_lt P) (by unfold pointMass;split_ifs <;> norm_num)
  · have E:=perturb_weighted_sum c w α v t (fun _=>1)
    simp only [mul_one] at E
    rw [E]
    simp_rw [sum_sub_distrib,←mul_sum,wm,am]
    ring
  · intro i
    rw [perturb_weighted_sum]
    simp_rw [A,basisCoord]
    simp
  · rw [perturb_weighted_sum]
    simp [Z]
#print axioms sharp_direction_attained
end
end MathProofs.CorrelationGapBlockGridReduction
