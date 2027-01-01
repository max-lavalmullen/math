import MathProofs.DecisionDispatchFeedbackApprox
import Mathlib.Topology.Order.IntermediateValue
namespace DecisionDispatch
open Set
noncomputable section
/-- A direct algebraic tangent inequality for all positive integer powers. -/
theorem positive_power_tangent (m:ℕ) (t u:ℝ) (ht:0≤t) (hu:0≤u):
    u^(m+1)+(m+1:ℕ)*u^m*(t-u)≤t^(m+1):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    have H:=mul_nonneg ht (sub_nonneg.mpr ih)
    have Z:0≤((m+1:ℕ):ℝ)*u^m*(t-u)^2:=by positivity
    push_cast at *
    simp only [pow_succ] at *
    nlinarith
def peakPolynomial (s:ℕ) (q t:ℝ):ℝ:=((2:ℝ)*s-2)*(1-q)*t^2-((2:ℝ)*s-1)*t+2*s*q
theorem general_peak_exists (s:ℕ) (hs:0<s) (q:ℝ) (hq:0<q) (h1:q<1/2):
    ∃ u:ℝ,q/(1-q)<u∧u<1∧peakPolynomial s q u=0:=by
  let a:=q/(1-q)
  have p:0<1-q:=by linarith
  have a0:0<a:=div_pos hq p
  have a1:a<1:=(div_lt_iff₀ p).mpr (by linarith)
  have A:peakPolynomial s q a>0:=by
    unfold peakPolynomial
    have E:a*(1-q)=q:=div_mul_cancel₀ _ p.ne'
    have F:((2:ℝ)*s-2)*(1-q)*a^2-((2:ℝ)*s-1)*a+2*s*q=a*(1-2*q):=by
      linear_combination (((2:ℝ)*s-2)*a-2*s)*E
    rw [F];exact mul_pos a0 (by linarith)
  have Z:peakPolynomial s q 1<0:=by unfold peakPolynomial;ring_nf;linarith
  have cont:Continuous (peakPolynomial s q):=by unfold peakPolynomial;fun_prop
  obtain ⟨u,hu,he⟩:=intermediate_value_Icc' a1.le cont.continuousOn
    (show (0:ℝ)∈Icc (peakPolynomial s q 1) (peakPolynomial s q a) from ⟨Z.le,A.le⟩)
  refine ⟨u,lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_,he⟩
  · intro H;rw [←H] at he;linarith
  · intro H;rw [H] at he;linarith
/-- Any root in the active interval is the strict global maximizing atom.
Convexity of the power and strict concavity of the numerator avoid
differentiation and also prove uniqueness. -/
theorem general_peak_sharp (s:ℕ) (hs:0<s) (q u:ℝ) (hq:0<q) (h1:q<1/2)
    (hu:q/(1-q)<u) (hu1:u<1) (root:peakPolynomial s q u=0):
    let C:=limitingFeedbackPayoff q u/u^(2*s)
    0<C ∧ ∀ t:ℝ,0≤t→t≤1→limitingFeedbackPayoff q t≤C*t^(2*s) ∧
        (t≠u→limitingFeedbackPayoff q t<C*t^(2*s)∨t=0):=by
  let A:=limitingFeedbackPayoff q u/u^(2*s)
  have p:0<1-q:=by linarith
  have up:0<u:=(div_pos hq p).trans hu
  have H:(1-q)*u-q>0:=by have Z:=(div_lt_iff₀ p).mp hu;linarith
  have E:limitingFeedbackPayoff q u=(1-u)*((1-q)*u-q):=by unfold limitingFeedbackPayoff;rw [max_eq_left H.le]
  have Ap:0<A:=by unfold A;rw [E];exact div_pos (mul_pos (by linarith) H) (by positivity)
  have V:A*u^(2*s)=(1-u)*((1-q)*u-q):=by unfold A;rw [div_mul_cancel₀ _ (pow_ne_zero _ up.ne'),E]
  let m:=2*s-1
  have me:m+1=2*s:=by unfold m;omega
  have T:((2*s:ℕ):ℝ)*A*u^m=1-2*(1-q)*u:=by
    apply mul_right_cancel₀ up.ne'
    have M:u^m*u=u^(2*s):=by rw [←pow_succ,me]
    calc
      _=((2*s:ℕ):ℝ)*(A*u^(2*s)):=by rw [←M];ring
      _=_:=by rw [V];unfold peakPolynomial at root;push_cast at *;linear_combination -root
  refine ⟨Ap,?_⟩
  intro t ht ht1
  change limitingFeedbackPayoff q t≤A*t^(2*s) ∧ (t≠u→limitingFeedbackPayoff q t<A*t^(2*s)∨t=0)
  have P:=positive_power_tangent m t u ht up.le
  rw [me] at P
  have Q:=mul_le_mul_of_nonneg_left P Ap.le
  have L:A*t^(2*s)≥(1-u)*((1-q)*u-q)+(1-2*(1-q)*u)*(t-u):=by
    calc
      _≥A*(u^(2*s)+(2*s:ℕ)*u^m*(t-u)):=Q
      _=_:=by rw [mul_add,V,show A*((2*s:ℕ)*u^m*(t-u))=(((2*s:ℕ):ℝ)*A*u^m)*(t-u) by ring,T]
  by_cases h:0≤(1-q)*t-q
  · rw [show limitingFeedbackPayoff q t=(1-t)*((1-q)*t-q) by unfold limitingFeedbackPayoff;rw [max_eq_left h]]
    have W:(1-u)*((1-q)*u-q)+(1-2*(1-q)*u)*(t-u)-(1-t)*((1-q)*t-q)=(1-q)*(t-u)^2:=by ring
    refine ⟨by nlinarith [mul_nonneg p.le (sq_nonneg (t-u))],?_⟩
    intro ne
    left
    nlinarith [mul_pos p (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  · rw [show limitingFeedbackPayoff q t=0 by unfold limitingFeedbackPayoff;rw [max_eq_right (le_of_not_ge h),mul_zero]]
    refine ⟨by positivity,?_⟩
    intro ne
    by_cases T:t=0
    · exact Or.inr T
    · exact Or.inl (mul_pos Ap (pow_pos (lt_of_le_of_ne ht (Ne.symm T)) _))
#print axioms positive_power_tangent
#print axioms general_peak_exists
#print axioms general_peak_sharp
end
end DecisionDispatch
