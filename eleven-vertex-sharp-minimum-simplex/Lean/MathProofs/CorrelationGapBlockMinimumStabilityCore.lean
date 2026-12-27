import MathProofs.CorrelationGapBlockSharpTV
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {T:Type*}[Fintype T][DecidableEq T]
def minSignedReward {T:Type*}[DecidableEq T](c:Fin 4→T)(α:T→Fin 4→ℝ)(σ:Fin 4→ℝ)(x:T):ℝ:=
  if ∃i,x=c i then 0 else (1+∑i,σ i*α x i)/2

/-- Each contact sign mask defines a linear lower bound on TV, and one
of the sixteen masks attains TV for every nonnegative distribution. -/
theorem min_signed_reward_representation {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)
    (pn:∀x,0≤p x)(A:∀i,α (c i)=basisCoord i)
    (H:∀i,w i=∑x,p x*α x i):
    (∀σ:Fin 4→ℝ,(∀i,σ i=1∨σ i= -1)→
        (∑x,p x*minSignedReward c α σ x)≤tvDistance p (basisMass c w)) ∧
    (∃σ:Fin 4→ℝ,(∀i,σ i=1∨σ i= -1)∧
        tvDistance p (basisMass c w)=∑x,p x*minSignedReward c α σ x):=by
  classical
  have E (σ:Fin 4→ℝ):∃τ:T→ℝ,
      (∀i,τ (c i)= -σ i)∧(∀x,(∀i,x≠c i)→τ x=1)∧
      (∑x,τ x*(p x-basisMass c w x))/2=∑x,p x*minSignedReward c α σ x:=by
    let τ:T→ℝ:=fun x=>if hx:∃i,x=c i then -σ (Classical.choose hx) else 1
    have tc:∀i,τ (c i)= -σ i:=by
      intro i
      unfold τ
      have ex:∃j,c i=c j:=⟨i,rfl⟩
      rw [dif_pos ex]
      have h:=Classical.choose_spec ex
      rw [inj h.symm]
    have tout:∀x,(∀i,x≠c i)→τ x=1:=by
      intro x hx
      unfold τ
      rw [dif_neg (fun h=>h.elim (fun i hi=>hx i hi))]
    refine ⟨τ,tc,tout,?_⟩
    simp_rw [direction_reconstruct c α p w H,mul_sum]
    rw [sum_comm]
    simp_rw [show ∀x y,τ y*(p x*direction c α x y)=p x*(direction c α x y*τ y) by intros;ring,←mul_sum,sum_div]
    apply sum_congr rfl
    intro x _
    rw [mul_div_assoc]
    congr 1
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      simp [minSignedReward,direction_basis_zero c α A]
    · have C':∀i,x≠c i:=fun i h=>C ⟨i,h⟩
      unfold direction
      simp_rw [sub_mul,sum_sub_distrib]
      rw [pointMass_sum_mul,basisMass_weighted_sum,tout x C']
      simp_rw [tc,mul_neg,sum_neg_distrib]
      rw [minSignedReward,if_neg C]
      congr 1
      simp [sub_neg_eq_add,mul_comm]
  constructor
  · intro σ ss
    obtain ⟨τ,tc,tout,F⟩:=E σ
    rw [←F]
    unfold tvDistance
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro x _
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      rw [tc]
      rcases ss i with h|h <;> rw [h] <;> simp only [neg_neg,mul_one,one_mul,neg_mul] <;>
        first | exact le_abs_self _ | simpa using neg_le_abs (p (c i)-basisMass c w (c i))
    · rw [tout x (fun i h=>C ⟨i,h⟩),one_mul]
      exact le_abs_self _
  · let σ:Fin 4→ℝ:=fun i=>if p (c i)≤w i then 1 else -1
    have ss:∀i,σ i=1∨σ i= -1:=by intro i;unfold σ;split_ifs <;> simp
    obtain ⟨τ,tc,tout,F⟩:=E σ
    refine ⟨σ,ss,?_⟩
    rw [←F]
    unfold tvDistance
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      rw [tc,basisMass_eval c inj]
      unfold σ
      split_ifs with h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
        ring
    · have C':∀i,x≠c i:=fun i h=>C ⟨i,h⟩
      rw [tout x C',basisMass_outside c w x C',sub_zero,one_mul,abs_of_nonneg (pn x)]


theorem min_signed_global_bound {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)
    (pn:∀x,0≤p x)(A:∀i,α (c i)=basisCoord i)
    (H:∀i,w i=∑x,p x*α x i)
    (cost:T→ℝ)(Z:∀i,cost (c i)=0)(j:Fin 4)(wj:w j=0)(K:ℝ)
    (B:∀σ:Fin 4→ℝ,(∀i,σ i=1∨σ i= -1)→
        ∃β:ℝ,0≤β∧∀x,(∀i,x≠c i)→minSignedReward c α σ x≤K*cost x+β*α x j):
    tvDistance p (basisMass c w)≤K*(∑x,p x*cost x):=by
  obtain ⟨σ,ss,he⟩:=(min_signed_reward_representation c inj α p w pn A H).2
  obtain ⟨β,hβ,F⟩:=B σ ss
  rw [he]
  have V:∀x,p x*minSignedReward c α σ x≤p x*(K*cost x+β*α x j):=by
    intro x
    apply mul_le_mul_of_nonneg_left _ (pn x)
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      rw [minSignedReward,if_pos ⟨i,rfl⟩,Z i,A i]
      have h:0≤basisCoord i j:=by unfold basisCoord;split_ifs <;> norm_num
      simpa using mul_nonneg hβ h
    · exact F x (fun i h=>C ⟨i,h⟩)
  have Q:=sum_le_sum (fun x (_:x∈(Finset.univ:Finset T))=>V x)
  have E:(∑x,p x*(K*cost x+β*α x j))=
      K*(∑x,p x*cost x)+β*w j:=by
    rw [H j,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [E,wj,mul_zero,add_zero] at Q
  exact Q

theorem sharp_direction_attained_weak (c:Fin 4→T)(inj:Function.Injective c)(w:Fin 4→ℝ)
    (α:T→Fin 4→ℝ)(v:T)(cost:T→ℝ)(out:∀i,v≠c i)
    (wp:∀i,0 ≤ w i)(wz:∀i,w i=0→α v i≤ 0)(wm:∑i,w i=1)(am:∑i,α v i=1)
    (A:∀i,α (c i)=basisCoord i)(Z:∀i,cost (c i)=0):
    ∃t:ℝ,0 < t∧
    (∀x,0 ≤ perturbMass c w α v t x)∧
    (∑x,perturbMass c w α v t x)=1∧
    (∀i,∑x,perturbMass c w α v t x*α x i=w i)∧
    (∑x,perturbMass c w α v t x*cost x)=t*cost v∧
    tvDistance (perturbMass c w α v t) (basisMass c w)=t*(1+∑i,|α v i|)/2:=by
  let f:Fin 4→ℝ:=fun i=>if w i=0 then 1 else w i/(1+|α v i|)
  have fp:∀i,0 < f i:=by
    intro i
    unfold f
    split_ifs with h
    · norm_num
    · exact div_pos (lt_of_le_of_ne (wp i) (Ne.symm h)) (by positivity)
  obtain ⟨j,_,hj⟩:=Finset.exists_min_image (Finset.univ:Finset (Fin 4)) f Finset.univ_nonempty
  let t:=f j
  have P:0 < t:=fp j
  have Q:∀i,0≤w i-t*α v i:=by
    intro i
    by_cases h:w i=0
    · rw [h,zero_sub]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos P.le (wz i h))
    have H:t ≤ f i:=hj i (mem_univ i)
    unfold f at H
    rw [if_neg h] at H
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

#print axioms min_signed_reward_representation
#print axioms min_signed_global_bound
#print axioms sharp_direction_attained_weak
end
end MathProofs.CorrelationGapBlockGridReduction
