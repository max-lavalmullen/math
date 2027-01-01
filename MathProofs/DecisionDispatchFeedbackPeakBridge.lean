import MathProofs.DecisionDispatchGeneralScalarPeak
namespace DecisionDispatch
open Set
noncomputable section
/-- The maximizing support witness is the unique active polynomial root;
this identifies the constant in the general operational gain theorem. -/
theorem general_feedback_constant_identification (s:ℕ) (hs:0<s) (q θ C u:ℝ)
    (hq:0<q) (h1:q<1/2) (hθ:θ∈Icc (q/4) 1)
    (eq:C=max 0 (limitingFeedbackPayoff q θ/θ^(2*s)))
    (bd:∀ t:ℝ,0≤t→t≤1→limitingFeedbackPayoff q t≤C*t^(2*s))
    (hu:q/(1-q)<u) (hu1:u<1) (root:peakPolynomial s q u=0):
    θ=u∧C=limitingFeedbackPayoff q u/u^(2*s):=by
  let P:=limitingFeedbackPayoff q u/u^(2*s)
  have p:0<1-q:=by linarith
  have up:0<u:=(div_pos hq p).trans hu
  have θp:0<θ:=(show 0<q/4 by positivity).trans_le hθ.1
  have S:=general_peak_sharp s hs q u hq h1 hu hu1 root
  change 0<P∧∀ t:ℝ,0≤t→t≤1→limitingFeedbackPayoff q t≤P*t^(2*s)∧
    (t≠u→limitingFeedbackPayoff q t<P*t^(2*s)∨t=0) at S
  have pc:P≤C:=(div_le_iff₀ (pow_pos up _)).mpr (bd u up.le hu1.le)
  have a:limitingFeedbackPayoff q θ/θ^(2*s)≤P:=(div_le_iff₀ (pow_pos θp _)).mpr (S.2 θ θp.le hθ.2).1
  have cp:C≤P:=by rw [eq];exact max_le S.1.le a
  have e:C=P:=le_antisymm cp pc
  refine ⟨?_,e⟩
  by_contra h
  have D:limitingFeedbackPayoff q θ<P*θ^(2*s):=(S.2 θ θp.le hθ.2).2 h |>.resolve_right θp.ne'
  have R:limitingFeedbackPayoff q θ/θ^(2*s)<P:=(div_lt_iff₀ (pow_pos θp _)).mpr D
  have Z:max 0 (limitingFeedbackPayoff q θ/θ^(2*s))<P:=max_lt S.1 R
  rw [←eq,e] at Z
  exact (lt_irrefl P) Z
/-- The explicit quadratic specializes to $2q$ in the pairwise/three-wise case. -/
theorem pairwise_peak_explicit (q u:ℝ) (root:peakPolynomial 1 q u=0):u=2*q:=by
  norm_num [peakPolynomial] at root
  linarith
/-- Closed-form leading success gain in the first adjacent marginal pair. -/
theorem pairwise_peak_gain (q:ℝ) (hq:0<q) (h1:q<1/2):
    limitingFeedbackPayoff q (2*q)/(2*q)^2/2=(1-2*q)^2/(8*q):=by
  have H:0≤(1-q)*(2*q)-q:=by nlinarith [mul_nonneg hq.le (show 0≤1-2*q by linarith)]
  unfold limitingFeedbackPayoff
  rw [max_eq_left H]
  field_simp [hq.ne']
  <;> ring
#print axioms general_feedback_constant_identification
#print axioms pairwise_peak_explicit
#print axioms pairwise_peak_gain
end
end DecisionDispatch
