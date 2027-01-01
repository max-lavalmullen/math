import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace DecisionDispatch
noncomputable section
def fourthPeak (q:ℝ):ℝ:=(3-Real.sqrt (9-32*q*(1-q)))/(4*(1-q))
def fourthExcess (q t:ℝ):ℝ:=(1-t)*((1-q)*t-q)
def fourthConstant (q:ℝ):ℝ:=fourthExcess q (fourthPeak q)/(fourthPeak q)^4
theorem fourth_peak_equation (q:ℝ) (h0:0<q) (h1:q<1/2):
    2*(1-q)*(fourthPeak q)^2-3*fourthPeak q+4*q=0:=by
  have D:0≤9-32*q*(1-q):=by nlinarith [sq_nonneg (q-1/2)]
  have S:=Real.sq_sqrt D
  have Q:1-q≠0:=by linarith
  unfold fourthPeak
  field_simp
  nlinarith
theorem fourth_peak_inside (q:ℝ) (h0:0<q) (h1:q<1/2):
    q/(1-q)<fourthPeak q ∧ fourthPeak q<1:=by
  have D:0≤9-32*q*(1-q):=by nlinarith [sq_nonneg (q-1/2)]
  have S:=Real.sq_sqrt D
  have Z:=Real.sqrt_nonneg (9-32*q*(1-q))
  have P:0<1-q:=by linarith
  have A:0<3-4*q:=by linarith
  have B:Real.sqrt (9-32*q*(1-q))<3-4*q:=by
    by_contra! H
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg Z A.le),mul_pos h0 (show 0<1-2*q by linarith)]
  have C:4*q-1<Real.sqrt (9-32*q*(1-q)):=by
    by_contra! H
    have K:0≤4*q-1:=Z.trans H
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg Z K),mul_pos (show 0<1-q by linarith) (show 0<1-2*q by linarith)]
  unfold fourthPeak
  constructor
  · apply (lt_div_iff₀ (by positivity:0<4*(1-q))).mpr
    calc
      q/(1-q)*(4*(1-q))=4*q:=by field_simp <;> ring
      _ < _:=by linarith
  · apply (div_lt_iff₀ (by positivity:0<4*(1-q))).mpr
    linarith
theorem fourth_constant_pos (q:ℝ) (h0:0<q) (h1:q<1/2):0<fourthConstant q:=by
  obtain ⟨L,U⟩:=fourth_peak_inside q h0 h1
  have H:0<fourthPeak q:=(div_pos h0 (by linarith)).trans L
  have Z:0<(1-q)*fourthPeak q-q:=by have A:=(div_lt_iff₀ (show 0<1-q by linarith)).mp L;nlinarith
  exact div_pos (mul_pos (by linarith) Z) (pow_pos H 4)
theorem fourth_scalar_sharp (q t:ℝ) (h0:0<q) (h1:q<1/2) (ht:0≤t) (ht1:t≤1):
    (1-t)*max ((1-q)*t-q) 0≤fourthConstant q*t^4:=by
  let u:=fourthPeak q
  let A:=fourthConstant q
  have ⟨L,U⟩:=fourth_peak_inside q h0 h1
  have up:0<u:=(div_pos h0 (by linarith)).trans L
  have Ap:0<A:=fourth_constant_pos q h0 h1
  have E:A*u^4=fourthExcess q u:=by unfold A fourthConstant u;field_simp
  have F:=fourth_peak_equation q h0 h1
  change 2*(1-q)*u^2-3*u+4*q=0 at F
  have T:4*A*u^3=1-2*(1-q)*u:=by
    apply mul_right_cancel₀ up.ne'
    unfold fourthExcess at E
    nlinarith
  by_cases H:0≤(1-q)*t-q
  · rw [max_eq_left H]
    have G:A*t^4-fourthExcess q t=(t-u)^2*(A*(t^2+2*u*t+3*u^2)+(1-q)):=by
      unfold fourthExcess at E ⊢
      linear_combination E+ (t-u)*T
    have N:0≤A*(t^2+2*u*t+3*u^2)+(1-q):=
      add_nonneg (mul_nonneg Ap.le (by positivity)) (by linarith)
    have V:=mul_nonneg (sq_nonneg (t-u)) N
    rw [←G] at V
    exact sub_nonneg.mp V
  · rw [max_eq_right (le_of_not_ge H),mul_zero]
    exact mul_nonneg Ap.le (pow_nonneg ht _)
/-- Uniform finite channel majorant, including the threshold neighborhood.
The correction vanishes with r, so the limiting coefficient is sharp. -/
theorem fourth_channel_majorant (q r d n t:ℝ) (h0:0<q) (h1:q<1/2)
    (hr:0≤r) (hd:q/2≤d) (hq:q=d+r) (mass:d+n*r=1)
    (ht:0≤t) (ht1:t≤1):
    (1-t)*max (n*r*t-d) 0≤(fourthConstant q+2*r/(q/2)^4)*t^4:=by
  have Cp:=fourth_constant_pos q h0 h1
  have P:0≤2*r/(q/2)^4:=by positivity
  by_cases h:0<n*r*t-d
  · have N:n*r≤1:=by linarith
    have K:n*r*t≤t:=by nlinarith [mul_le_mul_of_nonneg_right N ht]
    have A:q/2≤t:=by linarith
    have H:0≤1-t:=by linarith
    have E:n*r*t-d=(1-q)*t-q+r*(1+t):=by nlinarith [congrArg (fun x:ℝ=>x*t) mass,congrArg (fun x:ℝ=>x*t) hq]
    have Z:n*r*t-d≤max ((1-q)*t-q) 0+2*r:=by
      rw [E]
      nlinarith [le_max_left ((1-q)*t-q) 0,mul_le_mul_of_nonneg_left ht1 hr]
    have V:=mul_le_mul_of_nonneg_left Z H
    have W:=fourth_scalar_sharp q t h0 h1 ht ht1
    have R:2*r≤(2*r/(q/2)^4)*t^4:=by
      have D:0<(q/2)^4:=by positivity
      have K: (q/2)^4≤t^4:=pow_le_pow_left₀ (by linarith) A _
      have T:=mul_le_mul_of_nonneg_left K (show 0≤2*r/(q/2)^4 by positivity)
      rwa [div_mul_cancel₀ _ D.ne'] at T
    rw [max_eq_left h.le]
    nlinarith [mul_nonneg ht hr]
  · rw [max_eq_right (le_of_not_gt h),mul_zero]
    exact mul_nonneg (add_nonneg Cp.le P) (pow_nonneg ht _)
#print axioms fourth_channel_majorant
#print axioms fourth_peak_equation
#print axioms fourth_peak_inside
#print axioms fourth_constant_pos
#print axioms fourth_scalar_sharp
end
end DecisionDispatch
