import MathProofs.SequentialFiniteRiskThirdJet

/-! A coarse bound deliberately independent of t, T and count forecasts. -/
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1250000

private theorem abs_mul_bounded {x y m n : ℝ} (hx : |x| ≤ m) (hy : |y| ≤ n) :
    |x*y| ≤ m*n := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_scale_bounded {x m c : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ m) :
    |c*x| ≤ c*m := by
  rw [abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hx hc

theorem expHypJet₃_envelope {d A A₁ A₂ A₃ K K₁ K₂ K₃ B : ℝ}
    (hB : 1 ≤ B) (hA : A ≤ 0) (hd : |d| ≤ 1/2)
    (hA₁ : |A₁| ≤ B) (hA₂ : |A₂| ≤ B) (hA₃ : |A₃| ≤ B)
    (hK₁ : |K₁| ≤ B) (hK₂ : |K₂| ≤ B) (hK₃ : |K₃| ≤ B) :
    |expHypJet₃ d A A₁ A₂ A₃ K K₁ K₂ K₃| ≤ 88*B^3*Real.exp |K| := by
  have hBp : 0 ≤ B := zero_le_one.trans hB
  have hp₂ : B ≤ B^2 := by
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hBp
  have hp₃ : B^2 ≤ B^3 := by
    rw [pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (sq_nonneg B)
  have hA2 : |A₁^2| ≤ B^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hA₁ 2
  have hA3 : |A₁^3| ≤ B^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hA₁ 3
  have hK2 : |K₁^2| ≤ B^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hK₁ 2
  have hK3 : |K₁^3| ≤ B^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hK₁ 3
  have hP₀ : |A₁^3+3*A₁*A₂+A₃| ≤ 5*B^3 := by
    have hX := (abs_add_le (A₁^3+3*A₁*A₂) A₃).trans
      (add_le_add_right (abs_add_le ..) _)
    have hY : |3*A₁*A₂| ≤ 3*(B*B) := by
      rw [mul_assoc]
      exact abs_scale_bounded (by norm_num) (abs_mul_bounded hA₁ hA₂)
    rw [←pow_two] at hY
    linarith only [hX,hA3,hY,hA₃,hp₂,hp₃]
  have hP₁ : |3*(A₁^2+A₂)*K₁+3*A₁*K₂+K₃| ≤ 10*B^3 := by
    have hX := (abs_add_le (3*(A₁^2+A₂)*K₁+3*A₁*K₂) K₃).trans
      (add_le_add_right (abs_add_le ..) _)
    have hU : |A₁^2+A₂| ≤ 2*B^2 := (abs_add_le ..).trans (by linarith only [hA2,hA₂,hp₂])
    have hS : |3*(A₁^2+A₂)*K₁| ≤ 6*B^3 := by
      rw [mul_assoc]
      exact (abs_scale_bounded (by norm_num) (abs_mul_bounded hU hK₁)).trans_eq (by ring)
    have hY : |3*A₁*K₂| ≤ 3*B^2 := by
      rw [mul_assoc]
      exact (abs_scale_bounded (by norm_num) (abs_mul_bounded hA₁ hK₂)).trans_eq (by ring)
    linarith only [hX,hS,hY,hK₃,hp₂,hp₃]
  have hP₂ : |3*A₁*K₁^2+3*K₁*K₂| ≤ 6*B^3 := by
    have hX := abs_add_le (3*A₁*K₁^2) (3*K₁*K₂)
    have hS : |3*A₁*K₁^2| ≤ 3*B^3 := by
      rw [mul_assoc]
      exact (abs_scale_bounded (by norm_num) (abs_mul_bounded hA₁ hK2)).trans_eq (by ring)
    have hY : |3*K₁*K₂| ≤ 3*B^2 := by
      rw [mul_assoc]
      exact (abs_scale_bounded (by norm_num) (abs_mul_bounded hK₁ hK₂)).trans_eq (by ring)
    linarith only [hX,hS,hY,hp₃]
  rcases hyperbolic_risk_jet_envelope (x := K) hd with ⟨h₀,h₁,h₂,h₃⟩
  have hX₀ := abs_mul_bounded hP₀ h₀
  have hX₁ := abs_mul_bounded hP₁ h₁
  have hX₂ := abs_mul_bounded hP₂ h₂
  have hX₃ := abs_mul_bounded hK3 h₃
  unfold expHypJet₃
  rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hA) (abs_nonneg _)).trans
  rw [one_mul]
  refine (abs_add_le ..).trans ((add_le_add_right (abs_add_le ..) _).trans
    ((add_le_add_right (add_le_add_right (abs_add_le ..) _) _).trans ?_))
  nlinarith only [hX₀,hX₁,hX₂,hX₃]

theorem expHypJet₂_envelope {d A A₁ A₂ K K₁ K₂ B : ℝ}
    (hB : 1 ≤ B) (hA : A ≤ 0) (hd : |d| ≤ 1/2)
    (hA₁ : |A₁| ≤ B) (hA₂ : |A₂| ≤ B) (hK₁ : |K₁| ≤ B) (hK₂ : |K₂| ≤ B) :
    |expHypJet₂ d A A₁ A₂ K K₁ K₂| ≤ 24*B^2*Real.exp |K| := by
  have hBp : 0 ≤ B := zero_le_one.trans hB
  have hp₂ : B ≤ B^2 := by
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hBp
  have hA2 : |A₁^2| ≤ B^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hA₁ 2
  have hK2 : |K₁^2| ≤ B^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hK₁ 2
  have hP₀ : |A₁^2+A₂| ≤ 2*B^2 := (abs_add_le ..).trans (by linarith only [hA2,hA₂,hp₂])
  have hP₁ : |2*A₁*K₁+K₂| ≤ 3*B^2 := by
    have hS : |2*A₁*K₁| ≤ 2*B^2 := by
      rw [mul_assoc]
      exact (abs_scale_bounded (by norm_num) (abs_mul_bounded hA₁ hK₁)).trans_eq (by ring)
    exact (abs_add_le ..).trans (by linarith only [hS,hK₂,hp₂])
  rcases hyperbolic_risk_jet_envelope (x := K) hd with ⟨h₀,h₁,h₂,_⟩
  have hX₀ := abs_mul_bounded hP₀ h₀
  have hX₁ := abs_mul_bounded hP₁ h₁
  have hX₂ := abs_mul_bounded hK2 h₂
  unfold expHypJet₂
  rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hA) (abs_nonneg _)).trans
  rw [one_mul]
  refine (abs_add_le ..).trans ((add_le_add_right (abs_add_le ..) _).trans ?_)
  nlinarith only [hX₀,hX₁,hX₂]

#print axioms expHypJet₃_envelope
#print axioms expHypJet₂_envelope
end
end MathProofs.SequentialRobustLearning
