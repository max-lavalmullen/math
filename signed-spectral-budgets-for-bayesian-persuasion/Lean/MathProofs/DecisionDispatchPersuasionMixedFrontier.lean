import MathProofs.DecisionDispatchPersuasionMixedOptimal
namespace DecisionDispatch
open Finset
noncomputable section
/-- Cubic moment of the two-point law with mean a supported on r,L. -/
def persuasionCubicMean (L a r:ℝ):ℝ:=a*L^2-(L-a)*(L*r+r^2)
def persuasionSecondMean (L a r:ℝ):ℝ:=a*L-(L-a)*r

theorem persuasion_cubic_mean_endpoints (L a:ℝ):
    persuasionCubicMean L a 0=a*L^2 ∧ persuasionCubicMean L a a=a^3:=by
  unfold persuasionCubicMean;constructor <;> ring

theorem persuasion_cubic_mean_antitone (L a r R:ℝ) (aL:a < L)
    (Lpos:0 < L) (rn:0≤r) (rR:r≤R):
    persuasionCubicMean L a R≤persuasionCubicMean L a r:=by
  have G:persuasionCubicMean L a r-persuasionCubicMean L a R=
    (L-a)*(R-r)*(L+R+r):=by unfold persuasionCubicMean;ring
  have P:0≤(L-a)*(R-r)*(L+R+r):=mul_nonneg (mul_nonneg (sub_nonneg.mpr aL.le) (sub_nonneg.mpr rR)) (by linarith)
  linarith

/-- Exact moments of the partially pooled negative signal. -/
theorem persuasion_two_point_moments (L a r:ℝ) (ra:r≤a) (aL:a < L):
    let b:ℝ:=(a-r)/(L-r)
    let c:ℝ:=(L-a)/(L-r)
    0≤b ∧ 0≤c ∧ b+c=1 ∧ b*L+c*r=a ∧
    b*L^2+c*r^2=persuasionSecondMean L a r ∧
    b*L^3+c*r^3=persuasionCubicMean L a r:=by
  dsimp
  have P:0 < L-r:=sub_pos.mpr (ra.trans_lt aL)
  refine ⟨div_nonneg (sub_nonneg.mpr ra) P.le,div_nonneg (sub_nonneg.mpr aL.le) P.le,?_,?_,?_,?_⟩
  · field_simp [P.ne'] <;> ring
  · field_simp [P.ne'] <;> ring
  · unfold persuasionSecondMean;field_simp [P.ne'] <;> ring
  · unfold persuasionCubicMean;field_simp [P.ne'] <;> ring

/-- Every intermediate relative demand is attained by the exact cubic
moment equation. This closes the full interior range of the frontier. -/
theorem persuasion_frontier_root (L a R:ℝ) (ap:0 < a) (aL:a < L)
    (lo:a^2/L^2≤R) (hi:R≤1):
    ∃ r:ℝ,0≤r ∧ r≤a ∧ R*persuasionCubicMean L a r=a^3:=by
  have Lp:0 < L:=ap.trans aL
  have Rp:0 < R:=lt_of_lt_of_le (by positivity) lo
  let f(r:ℝ):ℝ:=R*persuasionCubicMean L a r
  have fc:Continuous f:=by unfold f persuasionCubicMean;fun_prop
  have F0:f 0≥a^3:=by
    unfold f
    rw [(persuasion_cubic_mean_endpoints L a).1]
    have H: a^2≤R*L^2:=(div_le_iff₀ (by positivity)).mp lo
    nlinarith [mul_le_mul_of_nonneg_left H ap.le]
  have Fa:f a≤a^3:=by
    unfold f
    rw [(persuasion_cubic_mean_endpoints L a).2]
    exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (one_mul _)
  have H: a^3∈Set.uIcc (f 0) (f a):=by rw [Set.uIcc_comm,Set.uIcc_of_le (Fa.trans F0)];exact ⟨Fa,F0⟩
  obtain ⟨r,hr,hrf⟩:=intermediate_value_uIcc (f:=f) fc.continuousOn H
  rw [Set.uIcc_of_le ap.le] at hr
  exact ⟨r,hr.1,hr.2,hrf⟩

/-- Supporting dual price at any interior parameter, exactly matching the
raw second-moment cost of the partly pooled witness. -/
theorem persuasion_frontier_price (L a r R:ℝ) (ap:0 < a) (aL:a < L)
    (rn:0≤r) (ra:r≤a) (bal:R*persuasionCubicMean L a r=a^3):
    ∃ d:ℝ,0 < d ∧ d≤1/L ∧ d*(L+2*r)=1 ∧
      persuasionCubicTangent d (-a) (-a)+R*persuasionCubicTangent d r a=
        a^2+R*persuasionSecondMean L a r:=by
  have Lp:0 < L:=ap.trans aL
  have P:0 < L+2*r:=by linarith
  let d:ℝ:=1/(L+2*r)
  have dp:0 < d:=by unfold d;positivity
  have H:d*(L+2*r)=1:=by unfold d;field_simp
  have du:d≤1/L:=by unfold d;exact one_div_le_one_div_of_le Lp (by linarith)
  have E:persuasionCubic d L=persuasionCubicTangent d r L:=by
    have G:=persuasion_cubic_tangent_gap d L r
    rw [H,sub_self,mul_zero] at G
    linarith
  have F:persuasionCubicTangent d r r=persuasionCubic d r:=by unfold persuasionCubicTangent;ring
  obtain ⟨bn,cn,S,M,S2,S3⟩:=persuasion_two_point_moments L a r ra aL
  let b:ℝ:=(a-r)/(L-r)
  let c:ℝ:=(L-a)/(L-r)
  change b+c=1 at S
  change b*L+c*r=a at M
  change b*L^2+c*r^2=persuasionSecondMean L a r at S2
  change b*L^3+c*r^3=persuasionCubicMean L a r at S3
  have G:persuasionCubicTangent d r a=b*persuasionCubic d L+c*persuasionCubic d r:=by
    rw [E,←F]
    unfold persuasionCubicTangent
    linear_combination -(persuasionCubic d r-(2*r-3*d*r^2)*r)*S-(2*r-3*d*r^2)*M
  refine ⟨d,dp,du,H,?_⟩
  rw [G]
  unfold persuasionCubicTangent persuasionCubic
  linear_combination R*S2-d*R*S3-d*bal
#print axioms persuasion_cubic_mean_endpoints
#print axioms persuasion_cubic_mean_antitone
#print axioms persuasion_two_point_moments
#print axioms persuasion_frontier_root
#print axioms persuasion_frontier_price
end
end DecisionDispatch
