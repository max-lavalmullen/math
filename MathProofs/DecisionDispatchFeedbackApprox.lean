import MathProofs.DecisionDispatchFourthAsymptoticLower
import MathProofs.DecisionDispatchTailRegionUpper
import MathProofs.DecisionDispatchGeneralTailRealization
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
def limitingFeedbackPayoff (q θ:ℝ):ℝ:=(1-θ)*max ((1-q)*θ-q) 0
def finiteFeedbackPayoff (q:ℝ) (n:ℕ) (θ:ℝ):ℝ:=(1-θ)*max ((n:ℝ)*feedbackR q n*θ-feedbackD q n) 0
theorem limiting_feedback_continuous (q:ℝ):Continuous (limitingFeedbackPayoff q):=by
  unfold limitingFeedbackPayoff
  fun_prop
theorem limiting_feedback_zero (q:ℝ) (hq:0<q) (h1:q<1) (θ:ℝ) (ht:θ<q/4):
    limitingFeedbackPayoff q θ=0:=by
  unfold limitingFeedbackPayoff
  rw [max_eq_right (by nlinarith [mul_lt_mul_of_pos_left ht (show 0<1-q by linarith)]),mul_zero]
theorem finite_feedback_slice (q:ℝ) (n:ℕ) (hn:0<n) (a:ℝ):
    finiteFeedbackPayoff q n (a/(n:ℝ))=sliceExcess n (feedbackR q n) (feedbackD q n) a:=by
  have N:(n:ℝ)≠0:=by positivity
  unfold finiteFeedbackPayoff sliceExcess
  rw [show (n:ℝ)*feedbackR q n*(a/(n:ℝ))=feedbackR q n*a by field_simp <;> ring]
  field_simp [N] <;> ring
/-- The dimension-dependent noisy channel approaches the limiting localized
payoff in the weighted norm needed for every fixed moment order. -/
theorem feedback_payoff_weighted_approx (q:ℝ) (hq:0<q) (h1:q<1)
    (s:ℕ) (ε:ℝ) (he:0<ε):
    ∀ᶠ n:ℕ in atTop,∀ θ:ℝ,0≤θ→θ≤1→
      |finiteFeedbackPayoff q n θ-limitingFeedbackPayoff q θ|≤
        ε*(if θ<q/4 then 0 else θ^(2*s)):=by
  let c:=q/4
  have cp:0<c:=by unfold c;positivity
  have A:=((feedback_nr_limit q hq h1).sub (tendsto_const_nhds (x:=1-q))).abs
  have B:=((feedback_d_limit q).sub (tendsto_const_nhds (x:=q))).abs
  simp only [sub_self,abs_zero] at A B
  have C:=A.add B
  simp only [add_zero] at C
  have P:=C.eventually_lt (tendsto_const_nhds (x:=ε*c^(2*s))) (by positivity)
  have D:=(tendsto_const_nhds (x:=q/2)).eventually_lt (feedback_d_limit q) (by linarith)
  filter_upwards [P,D,feedback_mass_eventual q hq h1] with n p d channel
  intro θ h0 ht
  by_cases z:θ<q/4
  · rw [if_pos z,limiting_feedback_zero q hq h1 θ z]
    have E:finiteFeedbackPayoff q n θ=0:=by
      unfold finiteFeedbackPayoff
      have nr:(n:ℝ)*feedbackR q n≤1:=by linarith [channel.2.2,channel.2.1]
      have Q:=mul_le_mul_of_nonneg_right nr h0
      rw [one_mul] at Q
      rw [max_eq_right (by linarith),mul_zero]
    rw [E];simp
  · rw [if_neg z]
    have W:|((n:ℝ)*feedbackR q n*θ-feedbackD q n)-((1-q)*θ-q)|≤
        |(n:ℝ)*feedbackR q n-(1-q)|+|feedbackD q n-q|:=by
      rw [show (n:ℝ)*feedbackR q n*θ-feedbackD q n-((1-q)*θ-q)=
        ((n:ℝ)*feedbackR q n-(1-q))*θ-(feedbackD q n-q) by ring]
      calc
        _≤|((n:ℝ)*feedbackR q n-(1-q))*θ|+|feedbackD q n-q|:=abs_sub _ _
        _≤_:=by rw [abs_mul,abs_of_nonneg h0];nlinarith [abs_nonneg ((n:ℝ)*feedbackR q n-(1-q))]
    have V:=abs_max_sub_max_le_abs ((n:ℝ)*feedbackR q n*θ-feedbackD q n) ((1-q)*θ-q) (0:ℝ)
    unfold finiteFeedbackPayoff limitingFeedbackPayoff
    rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
    calc
      _≤|max ((n:ℝ)*feedbackR q n*θ-feedbackD q n) 0-max ((1-q)*θ-q) 0|:=by
        apply mul_le_of_le_one_left (abs_nonneg _);linarith
      _≤_:= (V.trans W).trans (le_trans p.le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ cp.le (le_of_not_gt z) _) he.le))
#print axioms limiting_feedback_continuous
#print axioms limiting_feedback_zero
#print axioms finite_feedback_slice
#print axioms feedback_payoff_weighted_approx
end
end DecisionDispatch
