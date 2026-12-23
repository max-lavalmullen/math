import MathProofs.BetaBelowMean

/-! Exterior comparisons on the sides of a mean at or across one half. -/
namespace BetaTails
open Set
noncomputable section

theorem fixedMeanCDF_left_exterior {a b x : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) (hxm : x ≤ mean a b)
    (he : ¬ (a=b ∧ x=mean a b)) :
    StrictAntiOn (fixedMeanCDF a b x) (Ioi 0) := by
  intro k₁ hk₁ k₂ _ h
  rcases hxm.lt_or_eq with hlt | heq
  · simpa [fixedMeanCDF] using original_shifted_beta_below_mean_strict ha hab (δ := 0)
      le_rfl hk₁ h hx hlt
  · have hab' : a < b := lt_of_le_of_ne hab fun h => he ⟨h,heq⟩
    subst x
    simpa [fixedMeanCDF] using original_shifted_beta_at_mean_strict ha hab (δ := 0)
      le_rfl hk₁ h (Or.inl hab')

theorem mean_reflect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    mean b a = 1-mean a b := by
  unfold mean
  rw [add_comm b a]
  field_simp [(add_pos ha hb).ne']
  <;> ring

theorem fixedMeanCDF_right_exterior {a b x : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (hx : x < 1) (hxm : mean a b ≤ x)
    (he : ¬ (a=b ∧ x=mean a b)) :
    StrictMonoOn (fixedMeanCDF a b x) (Ioi 0) := by
  have ha := hb.trans_le hba
  have hx₀ : 0 ≤ x := (div_pos ha (add_pos ha hb)).le.trans hxm
  have hm := mean_reflect ha hb
  have he' : ¬ (b=a ∧ 1-x=mean b a) := by
    rintro ⟨hab,h⟩
    apply he
    exact ⟨hab.symm,by linarith⟩
  intro k₁ hk₁ k₂ hk₂ h
  have H := fixedMeanCDF_left_exterior hb hba (sub_pos.mpr hx) (by rw [hm]; linarith)
    he' hk₁ hk₂ h
  have H₁ := betaCDF_reflection (mul_pos hk₁ ha) (mul_pos hk₁ hb) hx₀ hx.le
  have H₂ := betaCDF_reflection (mul_pos hk₂ ha) (mul_pos hk₂ hb) hx₀ hx.le
  unfold fixedMeanCDF at H ⊢
  linarith only [H,H₁,H₂]

#print axioms fixedMeanCDF_left_exterior
#print axioms fixedMeanCDF_right_exterior
end
end BetaTails
