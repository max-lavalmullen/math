import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerRepresentation
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem prefix_tail_weighted_sum (f:ℕ→ℝ)(k:ℕ):
    (∑ j∈range k,((∑ i∈range k,f i)-(∑ i∈range (j+1),f i)))=∑ i∈range k,(i:ℝ)*f i:=by
  induction k with
  |zero=>simp
  |succ k ih=>
    rw [sum_range_succ (n:=k) (f:=fun j=>(∑ i∈range (k+1),f i)-(∑ i∈range (j+1),f i)),sub_self,add_zero]
    have E:(∑ j∈range k,((∑ i∈range (k+1),f i)-(∑ i∈range (j+1),f i)))=
      (∑ j∈range k,((∑ i∈range k,f i)-(∑ i∈range (j+1),f i)))+∑ j∈range k,f k:=by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [sum_range_succ (n:=k) (f:=f)]
      ring
    rw [E,ih,sum_const,nsmul_eq_mul,card_range,sum_range_succ]

theorem finite_geometric_weight_bound (r:ℝ)(r0:0≤r)(r1:r<1)(k:ℕ):
    (∑ i∈range k,(i:ℝ)*r^(i+1))≤r^2/(1-r)^2:=by
  have E:(1-r)*(∑ i∈range k,r^i)=1-r^k:=by
    induction k with
    |zero=>simp
    |succ k ih=>rw [sum_range_succ,mul_add,ih,pow_succ];ring
  have G:(∑ i∈range k,r^i)≤1/(1-r):=by
    apply (le_div_iff₀ (sub_pos.mpr r1)).mpr
    rw [mul_comm,E]
    exact sub_le_self _ (pow_nonneg r0 _)
  have J:(1-r)*(∑ i∈range k,(i:ℝ)*r^(i+1))=
      r^2*(∑ i∈range k,r^i)-(k:ℝ)*r^(k+1):=by
    clear E G
    induction k with
    |zero=>simp
    |succ k ih=>
      rw [sum_range_succ (n:=k) (f:=fun i:ℕ=>(i:ℝ)*r^(i+1)),mul_add,ih,
        sum_range_succ (n:=k) (f:=fun i:ℕ=>r^i),pow_succ r (k+1),pow_succ r k,Nat.cast_succ];ring
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr r1))).mpr
  have T:=mul_le_mul_of_nonneg_left G (sq_nonneg r)
  have P:0≤(k:ℝ)*r^(k+1):=by positivity
  have F:(∑ i∈range k,(i:ℝ)*r^(i+1))*(1-r)≤r^2/(1-r):=by
    rw [mul_comm,J]
    linarith only [T,P,show r^2*(1/(1-r))=r^2/(1-r) by ring]
  have H:=mul_le_mul_of_nonneg_right F (sub_nonneg.mpr r1.le)
  rw [show r^2/(1-r)*(1-r)=r^2 by field_simp [show 1-r≠0 by linarith]] at H
  nlinarith only [H]

theorem geometric_prefix_and_moment (P ρ:ℝ)(P0:0≤P)(ρp:0<ρ)(ρ1:ρ≤1)(k:ℕ):
    let f:=fun i:ℕ=>P*(1-ρ)^(i+1)
    (∑ i∈range k,f i)=P*(1-ρ)*(1-(1-ρ)^k)/ρ ∧
    (∑ j∈range k,((∑ i∈range k,f i)-(∑ i∈range (j+1),f i)))≤P*(1-ρ)^2/ρ^2:=by
  dsimp only
  constructor
  · have H:=iidHit_geom ρ k
    unfold iidHit at H
    rw [←mul_sum]
    have E:(∑ i∈range k,(1-ρ)^(i+1))=(1-ρ)*(∑ i∈range k,(1-ρ)^i):=by
      rw [mul_sum];apply sum_congr rfl;intros;rw [pow_succ,mul_comm]
    rw [E]
    field_simp [ρp.ne']
    nlinarith only [H,congrArg (fun x:ℝ=>P*(1-ρ)*x) H]
  · rw [prefix_tail_weighted_sum]
    have H:=finite_geometric_weight_bound (1-ρ) (sub_nonneg.mpr ρ1) (by linarith) k
    rw [show 1-(1-ρ)=ρ by ring] at H
    have E:(∑ i∈range k,(i:ℝ)*(P*(1-ρ)^(i+1)))=P*(∑ i∈range k,(i:ℝ)*(1-ρ)^(i+1)):=by
      rw [mul_sum];apply sum_congr rfl;intros;ring
    rw [E]
    exact (mul_le_mul_of_nonneg_left H P0).trans_eq (by ring)

#print axioms prefix_tail_weighted_sum
#print axioms finite_geometric_weight_bound
#print axioms geometric_prefix_and_moment
end
end HeterogeneousSure
end OrderValue
