import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace DecisionDispatch
open Finset
noncomputable section

def sliceScore (n r d k:ℝ):ℝ :=
  ((n+k)*|r*k+d|+(n-k)*|r*k-d|)/(2*n)

theorem slice_score_identity (n r d k:ℝ) (hn:0<n) (hr:0≤r) (hd:0≤d)
    (hk:0≤k) (hkn:k≤n) (mass:d+n*r=1) :
    sliceScore n r d k=max (k/n) (d+r*k^2/n) := by
  have s:0≤r*k+d:=by positivity
  have f : k/n-(d+r*k^2/n)=(n-k)*(r*k-d)/n := by
    apply (eq_div_iff hn.ne').2
    field_simp
    nlinarith [congrArg (fun x:ℝ=>x*k) mass]
  unfold sliceScore
  rw [abs_of_nonneg s]
  by_cases h:d≤r*k
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left]
    · have A:(n+k)*(r*k+d)+(n-k)*(r*k-d)=2*k:=by
        nlinarith [congrArg (fun x:ℝ=>x*k) mass]
      rw [A]
      ring
    · have N:0≤(n-k)*(r*k-d)/n:=div_nonneg (mul_nonneg (sub_nonneg.mpr hkn) (sub_nonneg.mpr h)) hn.le
      rw [←f] at N;linarith
  · have H:r*k≤d:=by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr H),max_eq_right]
    · apply (div_eq_iff (by positivity:2*n≠0)).2
      field_simp
      ring
    · have N:(n-k)*(r*k-d)/n≤0:=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hkn) (sub_nonpos.mpr H)) hn.le
      rw [←f] at N;linarith

theorem slice_excess (n r d k:ℝ) (hn:0<n) (hr:0≤r) (hd:0≤d)
    (hk:0≤k) (hkn:k≤n) (mass:d+n*r=1) :
    sliceScore n r d k=(d+r*k^2/n)+(n-k)*max (r*k-d) 0/n := by
  have f : k/n-(d+r*k^2/n)=(n-k)*(r*k-d)/n := by
    apply (eq_div_iff hn.ne').2
    field_simp
    nlinarith [congrArg (fun x:ℝ=>x*k) mass]
  rw [slice_score_identity n r d k hn hr hd hk hkn mass]
  by_cases h:d≤r*k
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left]
    · linarith
    · have N:0≤(n-k)*(r*k-d)/n:=div_nonneg (mul_nonneg (sub_nonneg.mpr hkn) (sub_nonneg.mpr h)) hn.le
      rw [←f] at N;linarith
  · have H:r*k≤d:=by linarith
    rw [max_eq_right (sub_nonpos.mpr H),mul_zero,zero_div,add_zero,max_eq_right]
    have N:(n-k)*(r*k-d)/n≤0:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hkn) (sub_nonpos.mpr H)) hn.le
    rw [←f] at N;linarith

theorem high_feedback_slice (n r d k:ℝ) (hn:0<n) (hr:0≤r) (hd:0≤d)
    (hk:0≤k) (hkn:k≤n) (mass:d+n*r=1) (hq:1/2≤d+r)
    (gap:k=n∨k≤n-2) :
    sliceScore n r d k=d+r*k^2/n := by
  rw [slice_excess n r d k hn hr hd hk hkn mass]
  rcases gap with h|h
  · rw [h,sub_self,zero_mul,zero_div,add_zero]
  · have H:r*k≤d:=by
      have A:=mul_le_mul_of_nonneg_left h hr
      nlinarith
    rw [max_eq_right (sub_nonpos.mpr H),mul_zero,zero_div,add_zero]

theorem high_feedback_law {Ω:Type} [Fintype Ω] (p k:Ω→ℝ) (n r d:ℝ)
    (hn:0<n) (hr:0≤r) (hd:0≤d) (mass:d+n*r=1) (hq:1/2≤d+r)
    (hk:∀ x,0≤k x) (hkn:∀ x,k x≤n) (gap:∀ x,k x=n∨k x≤n-2)
    (ps:∑ x,p x=1) (moment:∑ x,p x*(k x)^2=n) :
    (∑ x,p x*sliceScore n r d (k x))=d+r := by
  simp_rw [high_feedback_slice n r d _ hn hr hd (hk _) (hkn _) mass hq (gap _)]
  simp_rw [mul_add,←mul_div_assoc]
  rw [sum_add_distrib,←sum_mul,ps,one_mul,←sum_div]
  simp_rw [mul_comm (p _),mul_assoc]
  rw [←mul_sum]
  have moment' : (∑ i,k i^2*p i)=n := by simpa only [mul_comm] using moment
  rw [moment',mul_div_cancel_right₀ _ hn.ne']

#print axioms slice_score_identity
#print axioms slice_excess
#print axioms high_feedback_slice
#print axioms high_feedback_law
end
end DecisionDispatch
