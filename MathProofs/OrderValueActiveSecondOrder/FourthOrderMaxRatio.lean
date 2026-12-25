import MathProofs.OrderValueSureSymmetry.GroupNoHitTail
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderProductBound
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def iidHit (z:ℝ)(r:ℕ):ℝ:=1-(1-z)^r

theorem iidHit_step (z:ℝ)(r:ℕ):iidHit z (r+1)=iidHit z r+z*(1-z)^r:=by unfold iidHit;rw [pow_succ];ring

theorem iidHit_geom (z:ℝ)(r:ℕ):iidHit z r=z*(∑ i∈range r,(1-z)^i):=by
  induction r with
  |zero=>simp [iidHit]
  |succ r ih=>rw [iidHit_step,ih,sum_range_succ];ring

theorem hit_geom_lipschitz (x z:ℝ)(hz:0≤z)(hzx:z≤x)(hx:x≤1)(j:ℕ):
    (∑ i∈range j,((1-z)^i-(1-x)^i))≤(x-z)*(j:ℝ)*((j:ℝ)-1)/2:=by
  have P(i:ℕ):(1-z)^i-(1-x)^i≤(i:ℝ)*(x-z):=by
    induction i with
    |zero=>simp
    |succ i ih=>
      have I:0≤(1-z)^i:=pow_nonneg (by linarith) _
      have L:(1-z)^i≤1:=pow_le_one₀ (by linarith) (by linarith)
      have M:=mul_le_mul_of_nonneg_right ih (show 0≤1-x by linarith)
      have J:=mul_le_mul_of_nonneg_left L (sub_nonneg.mpr hzx)
      have K:0≤(i:ℝ)*(x-z)*x:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hzx)) (hz.trans hzx)
      rw [pow_succ,pow_succ,Nat.cast_succ]
      nlinarith only [M,J,K]
  calc
    _≤∑ i∈range j,(i:ℝ)*(x-z):=sum_le_sum fun i _=>P i
    _=(x-z)*(∑ i∈range j,(i:ℝ)):=by rw [mul_sum];apply sum_congr rfl;intros;ring
    _=_:=by
      have E:(∑ i∈range j,(i:ℝ))=(j:ℝ)*((j:ℝ)-1)/2:=by
        induction j with
        |zero=>simp
        |succ j ih=>rw [sum_range_succ,ih,Nat.cast_succ];ring
      rw [E];ring

/-- An exact ratio-of-hit-functions estimate.  It bounds the gain from
conditioning on a long sample, uniformly down to arbitrarily small
positive hit probability.  This is the scalar core of a possible
global fourth-order population comparison. -/
theorem iidHit_ratio_bound (z:ℝ)(z0:0<z)(z1:z≤1)(n j:ℕ)(np:0<n)(f:ℝ)(fl:iidHit z (2*n)≤f)(f1:f≤1):
    let x:=z/f
    iidHit z j/f≤ iidHit x j+(j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2):=by
  dsimp only
  let k:=1-z
  let x:=z/f
  have k0:0≤k:=by dsimp [k];linarith
  have k1:k≤1:=by dsimp [k];linarith
  have fz:z≤f:=by
    apply le_trans _ fl
    rw [show 2*n=1+(2*n-1) by omega]
    unfold iidHit
    rw [pow_add,pow_one]
    have L:k^(2*n-1)≤1:=pow_le_one₀ k0 k1
    have H:=mul_le_mul_of_nonneg_left L k0
    dsimp [k] at H
    linarith
  have fp:0<f:=z0.trans_le fz
  have x0:0<x:=div_pos z0 fp
  have x1:x≤1:=(div_le_one fp).mpr fz
  have zx:z≤x:=(le_div_iff₀ fp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left f1 z0.le])
  have E:x-z=x*(1-f):=by dsimp [x];field_simp [fp.ne'];ring
  have B:((n:ℝ)*z)*k^n≤f:=by
    apply le_trans _ fl
    rw [show 2*n=n+n by omega]
    rw [iidHit_geom,sum_range_add]
    change (n:ℝ)*z*k^n≤z*((∑ i∈range n,k^i)+∑ i∈range n,k^(n+i))
    have L:(n:ℝ)*k^n≤∑ i∈range n,k^i:=by
      calc
        _=∑ i∈range n,k^n:=by simp [nsmul_eq_mul]
        _≤_:=sum_le_sum fun i hi=>pow_le_pow_of_le_one k0 k1 (mem_range.mp hi).le
    have S:0≤∑ i∈range n,k^(n+i):=sum_nonneg fun _ _=>pow_nonneg k0 _
    nlinarith only [mul_le_mul_of_nonneg_left L z0.le,mul_nonneg z0.le S]
  have npR:0<(n:ℝ):=by exact_mod_cast np
  have B2:x*k^n≤1/(n:ℝ):=by
    dsimp [x]
    apply (le_div_iff₀ npR).mpr
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_one fp).mpr
    nlinarith only [B]
  have Q:x^2*(1-f)≤1/(n:ℝ)^2:=by
    have J:0≤x*k^n:=mul_nonneg x0.le (pow_nonneg k0 _)
    have H: (x*k^n)^2≤(1/(n:ℝ))^2:=pow_le_pow_left₀ J B2 2
    have E1:1-f≤k^(2*n):=by unfold iidHit at fl;dsimp [k];linarith
    calc
      _≤x^2*k^(2*n):=mul_le_mul_of_nonneg_left E1 (sq_nonneg _)
      _=(x*k^n)^2:=by rw [show 2*n=n+n by omega,pow_add];ring
      _≤_:=by simpa only [div_pow,one_pow] using H
  have L:=hit_geom_lipschitz x z z0.le zx x1 j
  have L2:=mul_le_mul_of_nonneg_left L x0.le
  have J:(iidHit z j/f-iidHit x j)=x*(∑ i∈range j,((1-z)^i-(1-x)^i)):=by
    rw [iidHit_geom,iidHit_geom,sum_sub_distrib];dsimp [x]
    ring
  change iidHit z j/f≤ iidHit x j+_
  have N:0≤(j:ℝ)*((j:ℝ)-1)/2:=by cases j with |zero=>simp |succ j=>rw [Nat.cast_succ];rw [show (j:ℝ)+1-1=(j:ℝ) by ring];positivity
  have U:=mul_le_mul_of_nonneg_right Q N
  rw [E] at L2
  have JJ: iidHit z j/f-iidHit x j≤x*(x-z)*(j:ℝ)*((j:ℝ)-1)/2:=by rw [J];nlinarith only [mul_le_mul_of_nonneg_left L x0.le]
  rw [E] at JJ
  nlinarith only [JJ,U,show (1/(n:ℝ)^2)*((j:ℝ)*((j:ℝ)-1)/2)=((j:ℝ)*((j:ℝ)-1))/(2*(n:ℝ)^2) by ring]

#print axioms iidHit_ratio_bound
end
end HeterogeneousSure
end OrderValue
