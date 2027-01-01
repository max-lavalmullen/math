import MathProofs.DecisionDispatchBiasedOption
namespace DecisionDispatch
noncomputable section
/-- The odd-order option ratio is uniformly reduced by a strict factor
relative to the even order on the whole active interval. -/
theorem biased_option_odd_strict_factor (p a y:ℝ) (s:ℕ)
    (hp:0<p) (ha:0<a) (hy:a≤y):
    biasedOptionRatio p a s true y≤(p/(p+a))*biasedOptionRatio p a s false y ∧
      p/(p+a)<1:=by
  have Y:0<y:=ha.trans_le hy
  have PA:0<p+a:=by positivity
  have PY:0<p+y:=by positivity
  have R:0≤(y-a)/y^(2*s):=div_nonneg (sub_nonneg.mpr hy) (pow_nonneg Y.le _)
  have Q:p/(p+y)≤p/(p+a):=div_le_div_of_nonneg_left hp.le PA (by linarith)
  refine ⟨?_,(div_lt_one PA).mpr (by linarith)⟩
  unfold biasedOptionRatio
  simp only [if_true,Bool.false_eq_true,if_false]
  calc
    _=(p/(p+y))*((y-a)/y^(2*s)):=by field_simp [PY.ne',Y.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_right Q R
#print axioms biased_option_odd_strict_factor
end
end DecisionDispatch
