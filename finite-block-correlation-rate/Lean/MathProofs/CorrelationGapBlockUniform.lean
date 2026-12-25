import MathProofs.CorrelationGapBlockAverage
import MathProofs.CorrelationGapBlockRate
import Mathlib.Analysis.MeanInequalities
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open Filter Topology
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform second-order upper Taylor envelope for x^m on [0,1],
proved by an exact remainder recurrence. -/
theorem power_taylor_upper (n:ℕ)(a t:ℝ)(a0:0≤a)(a1:a≤1)(t0:0≤t)(t1:t≤1):
    t^(n+1)-a^(n+1)-((n+1:ℕ):ℝ)*a^n*(t-a)≤
      ((n+1:ℕ):ℝ)*(n:ℝ)/2*(t-a)^2:=by
  induction n with
  |zero=>norm_num <;> ring_nf <;> norm_num
  |succ n ih=>
    have H:t^(n+1+1)-a^(n+1+1)-((n+1+1:ℕ):ℝ)*a^(n+1)*(t-a)=
        t*(t^(n+1)-a^(n+1)-((n+1:ℕ):ℝ)*a^n*(t-a))+
          ((n+1:ℕ):ℝ)*a^n*(t-a)^2:=by
      push_cast
      rw [pow_succ t (n+1),pow_succ a (n+1),pow_succ a n]
      ring
    change t^(n+1+1)-a^(n+1+1)-((n+1+1:ℕ):ℝ)*a^(n+1)*(t-a)≤_
    rw [H]
    have R0:0≤((n+1:ℕ):ℝ)*(n:ℝ)/2*(t-a)^2:=by positivity
    have B:=mul_le_mul_of_nonneg_left ih t0
    have C:t*(((n+1:ℕ):ℝ)*(n:ℝ)/2*(t-a)^2)≤((n+1:ℕ):ℝ)*(n:ℝ)/2*(t-a)^2:=by
      simpa using mul_le_mul_of_nonneg_right t1 R0
    have D:((n+1:ℕ):ℝ)*a^n*(t-a)^2≤((n+1:ℕ):ℝ)*(t-a)^2:=by
      exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ a0 a1) (Nat.cast_nonneg (α:=ℝ) (n+1))) (sq_nonneg _)
    push_cast at *
    nlinarith only [B,C,D]

theorem coverage_ge_balanced {m l:ℕ}(hm:0<m)(hl:0<l)(S:Bundle (Ground m l)):
    1-(1-meanOccupancy S)^m≤coverage S:=by
  let z i:=1-occupancy S i
  have hnR:0<(m:ℝ):=by exact_mod_cast hm
  have hz:∀ i:Fin m,0≤z i:=fun i=>sub_nonneg.mpr (occupancy_bounds hl S i).2
  have h:=Real.geom_mean_le_arith_mean univ (fun _ : Fin m=>(1:ℝ)) z
    (by simp) (by simpa using hnR) (by simpa using hz)
  simp only [Real.rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at h
  have hpro:0≤∏ i,z i:=prod_nonneg fun i _=>hz i
  have hmul:=pow_le_pow_left₀ (Real.rpow_nonneg hpro _) h m
  rw [←Real.rpow_mul_natCast hpro,inv_mul_cancel₀ hnR.ne',Real.rpow_one] at hmul
  have E:(∑ i:Fin m,z i)/(m:ℝ)=1-meanOccupancy S:=by
    unfold z meanOccupancy
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp [hnR.ne'] <;> ring
  rw [E] at hmul
  unfold coverage
  linarith only [hmul]

theorem meanOccupancy_variance {m l:ℕ}(hm:0<m)(hl:0<l)(q:Law (Ground m l))(p:ℝ)
    (hq:IsPI q (fun _=>p)):
    expect q (fun S=>(meanOccupancy S-p)^2)=p*(1-p)/((m:ℝ)*(l:ℝ)):=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have E:∀ S:Bundle (Ground m l),meanOccupancy S-p=(∑ i:Fin m,(occupancy S i-p))/(m:ℝ):=by
    intro S
    unfold meanOccupancy
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp [mp.ne'] <;> ring
  have V:expect q (fun S=>(∑ i:Fin m,(occupancy S i-p))^2)=(m:ℝ)*(p*(1-p)/(l:ℝ)):=by
    rw [show (fun S=>(∑ i:Fin m,(occupancy S i-p))^2)=
        (fun S=>∑ i:Fin m,∑ k:Fin m,(occupancy S i-p)*(occupancy S k-p)) by
      funext S;rw [pow_two,sum_mul];simp_rw [mul_sum]]
    rw [expect_fn_sum]
    simp_rw [expect_fn_sum,occupancy_covariance hl q p hq]
    simp <;> ring
  simp_rw [E,div_pow,div_eq_mul_inv,mul_comm _ ((m:ℝ)^2)⁻¹]
  rw [expect_fn_scale,V]
  field_simp [mp.ne'] <;> ring

/-- All pairwise-independent laws on the block instance, not only
optimizers, remain within the same explicit error of the product value. -/
theorem pairwise_block_coverage_lower {m l:ℕ}(hm:0<m)(hl:0<l)(q:Law (Ground m l))(p:ℝ)
    (p0:0≤p)(p1:p≤1)(hq:IsPI q (fun _=>p)):
    1-(1-p)^m-((m:ℝ)-1)*p*(1-p)/(2*(l:ℝ))≤expect q coverage:=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have H:∀ S:Bundle (Ground m l),
      1-(1-p)^m+((m:ℝ)*(1-p)^(m-1))*(meanOccupancy S-p)-
      ((m:ℝ)*((m:ℝ)-1)/2)*(meanOccupancy S-p)^2≤coverage S:=by
    intro S
    have B:=meanOccupancy_bounds hm hl S
    have T:=power_taylor_upper (m-1) (1-p) (1-meanOccupancy S) (by linarith) (by linarith) (by linarith only [B.2]) (by linarith only [B.1])
    rw [show m-1+1=m by omega,Nat.cast_sub (by omega : 1≤m),Nat.cast_one] at T
    have J:=coverage_ge_balanced hm hl S
    nlinarith only [T,J,show (1-meanOccupancy S-(1-p))^2=(meanOccupancy S-p)^2 by ring]
  have E:expect q (fun S=>1-(1-p)^m+((m:ℝ)*(1-p)^(m-1))*(meanOccupancy S-p)-
      ((m:ℝ)*((m:ℝ)-1)/2)*(meanOccupancy S-p)^2)≤expect q coverage:=by
    unfold expect
    exact sum_le_sum (fun S _=>mul_le_mul_of_nonneg_left (H S) (hq.nonneg S))
  have Z:expect q (fun S=>meanOccupancy S-p)=0:=by
    rw [expect_fn_sub,meanOccupancy_mean hm hl q p hq,expect_fn_const q _ hq.toHasMarginals,sub_self]
  rw [expect_fn_sub,expect_fn_add,expect_fn_const q _ hq.toHasMarginals,expect_fn_scale,expect_fn_scale,Z,mul_zero,add_zero,meanOccupancy_variance hm hl q p hq] at E
  have Eq:((m:ℝ)*((m:ℝ)-1)/2)*(p*(1-p)/((m:ℝ)*(l:ℝ)))=((m:ℝ)-1)*p*(1-p)/(2*(l:ℝ)):=by
    field_simp [mp.ne'] <;> ring
  rwa [Eq] at E

/-- The uniform two-sided estimate holds at every common marginal p,
not only the asymptotically extremal choice p=1/m. -/
theorem pairwise_block_uniform_bound_general {m l:ℕ}(hm:0<m)(hl:0<l)
    (q:Law (Ground m l))(p:ℝ)(p0:0≤p)(p1:p≤1)(hq:IsPI q (fun _=>p)):
    |expect q coverage-(1-(1-p)^m)|≤((m:ℝ)-1)*p*(1-p)/(2*(l:ℝ)):=by
  have L:=pairwise_block_coverage_lower hm hl q p p0 p1 hq
  have H:=pairwise_block_coverage_bound hm hl q p hq
  exact abs_le.mpr ⟨by linarith only [L],by linarith only [H]⟩

/-- Uniform two-sided estimate at the instance's designated marginals. -/
theorem pairwise_block_uniform_bound (m l:ℕ)(hm:0<m)(hl:0<l)(q:Law (Ground m l))
    (hq:IsPI q (fun _=>1/(m:ℝ))):
    |expect q coverage-(1-(1-1/(m:ℝ))^m)|≤((m:ℝ)-1)^2/(2*(m:ℝ)^2*(l:ℝ)):=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have mx:1≤(m:ℝ):=by exact_mod_cast hm
  have L:=pairwise_block_coverage_lower hm hl q (1/(m:ℝ)) (by positivity) ((div_le_one mp).mpr mx) hq
  have H:=pairwise_block_coverage_bound hm hl q (1/(m:ℝ)) hq
  have E:((m:ℝ)-1)*(1/(m:ℝ))*(1-1/(m:ℝ))/(2*(l:ℝ))=((m:ℝ)-1)^2/(2*(m:ℝ)^2*(l:ℝ)):=by
    field_simp [mp.ne'] <;> ring
  rw [E] at L H
  exact abs_le.mpr ⟨by linarith only [L],by linarith only [H]⟩

#print axioms power_taylor_upper
#print axioms coverage_ge_balanced
#print axioms meanOccupancy_variance
#print axioms pairwise_block_coverage_lower
#print axioms pairwise_block_uniform_bound_general
#print axioms pairwise_block_uniform_bound
end
end MathProofs.CorrelationGapBlock
