import MathProofs.DecisionDispatchPersuasionLocalizedCharge
import MathProofs.DecisionDispatchBiasedWeightedRegion
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
theorem persuasion_odd_eventual_upper (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (c a ε:ℝ) (hc:0<c) (ca:c<a) (he:0<ε):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
      (M:biasedMarginal p μ F (2*(s+1)+1)) (w:Ω→ℝ)
      (wn:∀ i,0≤w i) (wu:∀ i,w i≤μ i)
      (ob:a*(∑ i,w i)≤∑ i,w i*centeredFraction p (F i)),
      (n:ℝ)^(s+1)*(∑ i,w i)*(a-c)^(2*(s+1))*(p+a)≤
        p*((s+1).factorial:ℝ)*(p*(1-p))^(s+1)+ε:=by
  let m:=2*(s+1)
  let g:=persuasionOddTest p c m
  filter_upwards [biased_weighted_region_eventual p hp hp1 s true c ε hc he] with n R
  intro Ω _ μ F mn ms M w wn wu ob
  obtain ⟨z,t,zn,tl,tu,zb,bal,approx⟩:=R Ω μ F mn ms (by simpa using M)
  have GB:∀ x,-p≤x → x≤1-p → |g x|≤1:=by
    intro x _ xu
    obtain ⟨gn,gu⟩:=persuasion_odd_test_bounds p c m hp hc x xu
    rw [abs_of_nonneg gn];exact gu
  have G0:∀ x,|x|<c → g x=0:=fun x hx=>persuasion_odd_test_local p c m x hx
  have C:∀ i,g (t i)≤p+t i:=by
    intro i
    unfold g persuasionOddTest
    split
    next H =>
      have X:0<t i:=hc.trans H
      have N:0≤(t i-c)/t i:=div_nonneg (sub_nonneg.mpr H.le) X.le
      have K:(t i-c)/t i≤1:=(div_le_iff₀ X).2 (by linarith)
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ N K) (by linarith [tl i])).trans_eq (one_mul _)
    next H =>linarith [tl i]
  have D:∑ i,z i*g (t i)≤p*((s+1).factorial:ℝ)*(p*(1-p))^(s+1):=by
    calc
      _≤∑ i,z i*(p+t i):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (C i) (zn i)
      _=p*(∑ i,z i):=by
        simp_rw [mul_add,sum_add_distrib,←sum_mul,bal rfl,add_zero];ring
      _≤_:=by simpa [mul_assoc] using mul_le_mul_of_nonneg_left zb hp.le
  have U:= (abs_le.mp (approx g G0 GB)).2
  let t0(i:Ω):ℝ:=centeredFraction p (F i)
  let f(x:ℝ):ℝ:=(max 0 (x-c))^m*(1+max c x/p)
  have fn:∀ x,0≤f x:=by intro x;unfold f;have H:0 ≤ max c x:=hc.le.trans (le_max_left _ _);positivity
  have A:=persuasion_odd_hinge w t0 wn p c a hp hc.le ca ob m
  have L:(∑ i,w i*(max 0 (t0 i-c))^m*(1+max c (t0 i)/p)) ≤∑ i,μ i*f (t0 i):=by
    calc
      _=∑ i,w i*f (t0 i):=by simp [f,mul_assoc]
      _≤_:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (wu i) (fn _)
  have H:=mul_le_mul_of_nonneg_left (A.trans L) (show 0≤(n:ℝ)^(s+1)*p by positivity)
  have E:(∑ i,μ i*(t0 i)^m*g (t0 i))=p*(∑ i,μ i*f (t0 i)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,persuasion_odd_test_charge p c m hp hc (by unfold m;omega)]
    unfold f
    ring
  change (n:ℝ)^(s+1)*(∑ i,μ i*(t0 i)^m*g (t0 i)) - ∑ i,z i*g (t i)≤ε at U
  rw [E] at U
  have Z:(n:ℝ)^(s+1)*(∑ i,w i)*(a-c)^m*(p+a)=
      ((n:ℝ)^(s+1)*p)*((∑ i,w i)*(a-c)^m*(1+a/p)):=by
    field_simp [ne_of_gt hp];ring
  change (n:ℝ)^(s+1)*(∑ i,w i)*(a-c)^m*(p+a)≤_
  rw [Z]
  calc
    _≤_:=H
    _≤_:=by nlinarith [U,D]
#print axioms persuasion_odd_eventual_upper
end
end DecisionDispatch
