import MathProofs.SequentialLocalCoefficientDerivatives

/-! Wrong-state likelihood is bounded globally, while correct-state likelihood
grows exponentially from a fixed positive-strength band. -/
open scoped Topology
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem halfLogOdds_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ≤ (Real.log (1+x)-Real.log (1-x))/2 := by
  let f := fun y : ℝ ↦ localLogTilt 1 1 y-y
  have hAcc (y : ℝ) : localAccuracy 1 y = y := by simp [localAccuracy]
  have hf (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (1/(1-y^2)-1) y := by
    have h : |localAccuracy 1 y| < 1 := by rw [hAcc]; exact abs_lt.mpr hy
    simpa [f,timeRatio,localVariance] using
      (localLogTilt_deriv (t := 1) (by norm_num : 0 < (1:ℕ)) h).sub (hasDerivAt_id y)
  have hm : MonotoneOn f (Ioo (-1:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo (-1:ℝ) 1)
    · exact fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [isOpen_Ioo.interior_eq] at hy
      exact (hf y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [isOpen_Ioo.interior_eq] at hy
      rw [(hf y hy).deriv,sub_nonneg,le_div_iff₀]
      · nlinarith
      · nlinarith [abs_lt.mpr hy,sq_abs y,abs_nonneg y]
  have hzero : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hxin : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,hx1⟩
  have H := hm hzero hxin hx0
  simpa [f,localLogTilt,hAcc,sub_nonneg] using H

theorem localLogTilt_ge {T t : ℕ} {a : ℝ} (ha : 0 ≤ a) (hX : localAccuracy T a < 1) :
    a*Real.sqrt (timeRatio T t) ≤ localLogTilt T t a := by
  have h := mul_le_mul_of_nonneg_left (halfLogOdds_ge (by unfold localAccuracy; positivity) hX)
    (Real.sqrt_nonneg (t:ℝ))
  calc
    _ = Real.sqrt (t:ℝ)*localAccuracy T a := by
      rw [timeRatio,Real.sqrt_div (by positivity),localAccuracy]; ring
    _ ≤ _ := h

theorem localLogBaseline_nonpos {T t : ℕ} {a : ℝ} (hX : |localAccuracy T a| < 1) :
    localLogBaseline T t a ≤ 0 := by
  have h : 0 < 1-(localAccuracy T a)^2 := by
    simpa [localVariance_eq] using localVariance_pos hX
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Real.log_nonpos h.le (by nlinarith [sq_nonneg (localAccuracy T a)]))

theorem localLogBaseline_lower {T t : ℕ} {a : ℝ} (ht : t ≤ T)
    (hX : (localAccuracy T a)^2 ≤ 1/2) : -a^2 ≤ localLogBaseline T t a := by
  let y := (localAccuracy T a)^2
  have hy : 0 ≤ y := sq_nonneg _
  have hv : 0 < 1-y := by linarith
  have low := Real.one_sub_inv_le_log_of_pos hv
  have hQ : -2*y ≤ 1-(1-y)⁻¹ := by
    rw [← sub_nonneg]
    have H : 0 ≤ ((1-y)-(1:ℝ))+2*y*(1-y) := by nlinarith [mul_nonneg hy (show 0 ≤ 1-2*y by linarith)]
    convert (div_nonneg H hv.le) using 1
    field_simp [hv.ne']; ring
  have he : (t:ℝ)*y ≤ a^2 := by
    change (t:ℝ)*(localAccuracy T a)^2 ≤ a^2
    rw [localAccuracy,div_pow,Real.sq_sqrt (by positivity)]
    by_cases hT : T = 0
    · simpa [hT] using (sq_nonneg a)
    · have hpos : (0:ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
      have ht' : (t:ℝ) ≤ T := by exact_mod_cast ht
      rw [← mul_div_assoc,div_le_iff₀ hpos]
      simpa [mul_comm] using mul_le_mul_of_nonneg_right ht' (sq_nonneg a)
  calc
    -a^2 ≤ -(t:ℝ)*y := by linarith
    _ = (t:ℝ)/2*(-2*y) := by ring
    _ ≤ localLogBaseline T t a := mul_le_mul_of_nonneg_left (hQ.trans low) (by positivity)

theorem finite_wrongState_ratio_le_one {T t k : ℕ} {a : ℝ} (ht : 0 < t) (hk : k ≤ t)
    (ha : 0 ≤ a) (hX : |localAccuracy T a| < 1) (hz : 0 ≤ normalizedCount t k) :
    relativeCount (localAccuracy T a) t k false ≤ 1 := by
  rw [relativeCount_local_affine ht hk hX false]
  have hβ : 0 ≤ localLogTilt T t a := le_trans (by positivity)
    (localLogTilt_ge (t := t) ha (abs_lt.mp hX).2)
  have h0 : localLogBaseline T t a + (-1)*localLogTilt T t a*normalizedCount t k ≤ 0 := by
    linarith [localLogBaseline_nonpos (t := t) hX,mul_nonneg hβ hz]
  simpa only [Bool.false_eq_true,↓reduceIte,Real.exp_zero] using Real.exp_le_exp.mpr h0

theorem finite_correctState_ratio_lower {T t k : ℕ} {a ℓ L δ : ℝ} (ht : 0 < t) (hTt : t ≤ T) (hk : k ≤ t)
    (hℓ : 0 ≤ ℓ) (hla : ℓ ≤ a) (haL : a ≤ L) (hδ : δ ≤ timeRatio T t)
    (hX : (localAccuracy T a)^2 ≤ 1/2) (hz : 0 ≤ normalizedCount t k) :
    Real.exp (-L^2 + ℓ*Real.sqrt δ*normalizedCount t k) ≤ relativeCount (localAccuracy T a) t k true := by
  have hA : |localAccuracy T a| < 1 := by
    nlinarith [sq_abs (localAccuracy T a), abs_nonneg (localAccuracy T a)]
  rw [relativeCount_local_affine ht hk hA true,Real.exp_le_exp]
  have hβ := localLogTilt_ge (t := t) (hℓ.trans hla) (abs_lt.mp hA).2
  have hb : ℓ*Real.sqrt δ ≤ localLogTilt T t a := (mul_le_mul hla
    (Real.sqrt_le_sqrt hδ) (Real.sqrt_nonneg _) (hℓ.trans hla)).trans hβ
  have hα := localLogBaseline_lower hTt hX
  have hsq : a^2 ≤ L^2 := by nlinarith [hℓ.trans hla,mul_nonneg (sub_nonneg.mpr haL) (show 0 ≤ L+a by linarith)]
  simp only [↓reduceIte,one_mul]
  linarith [mul_le_mul_of_nonneg_right hb hz]

#print axioms finite_wrongState_ratio_le_one
#print axioms finite_correctState_ratio_lower
end
end MathProofs.SequentialRobustLearning
