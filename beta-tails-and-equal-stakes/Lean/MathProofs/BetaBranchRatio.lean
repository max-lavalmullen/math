import MathProofs.BetaBranches

/-! Strict ordering of matched beta levels. The proof compares candidate
slopes globally on intervals, without assuming an unverified inverse derivative. -/
namespace BetaTails
open Set

noncomputable section

theorem mul_level_lt {A r u : ℝ} (hA : 0 < A) (hr : r ≤ A)
    (hu : 0 ≤ u) (hu₁ : u < 1) : r*u < A := by
  calc
    r*u ≤ A*u := mul_le_mul_of_nonneg_right hr hu
    _ < A := by simpa using mul_lt_mul_of_pos_left hu₁ hA

theorem levelDifference_continuous {A r : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hrA : r ≤ A) :
    ContinuousOn (levelDifference A r) (Ico 0 1) := by
  intro u hu
  exact (hasDerivAt_levelDifference hA hr hu.1 hu.2 (mul_level_lt hA hrA hu.1 hu.2)).continuousAt.continuousWithinAt

theorem levelDifference_one_neg {A u : ℝ} (hA : 1 < A) (hu : 0 < u) (hu₁ : u < 1) :
    levelDifference A 1 u < 0 := by
  have hA₀ : 0<A := by linarith
  have hd : StrictAntiOn (levelDifference A 1) (Ico 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (levelDifference_continuous hA₀ zero_le_one hA.le)
    intro v hv
    rw [interior_Ico] at hv
    apply (levelDifference_deriv_sign hA₀ zero_le_one hv.1 hv.2
      (mul_level_lt hA₀ hA.le hv.1.le hv.2)).2.mpr
    simpa using (mul_pos (sub_pos.mpr hA) hv.1)
  simpa [levelDifference_zero] using hd (show (0 : ℝ) ∈ Ico 0 1 by norm_num) ⟨hu.le,hu₁⟩ hu

theorem levelDifference_A_pos {A u : ℝ} (hA : 1 < A) (hu : 0 < u) (hu₁ : u < 1) :
    0 < levelDifference A A u := by
  have hA₀ : 0<A := by linarith
  have hd : StrictMonoOn (levelDifference A A) (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (levelDifference_continuous hA₀ hA₀.le le_rfl)
    intro v hv
    rw [interior_Ico] at hv
    apply (levelDifference_deriv_sign hA₀ hA₀.le hv.1 hv.2
      (mul_level_lt hA₀ le_rfl hv.1.le hv.2)).1.mpr
    have hprod := mul_pos (mul_pos (sub_pos.mpr hA) hA₀) (sub_pos.mpr hv.2)
    linarith only [hprod]
  simpa [levelDifference_zero] using hd (show (0 : ℝ) ∈ Ico 0 1 by norm_num) ⟨hu.le,hu₁⟩ hu

theorem matched_slope_bound {A u v : ℝ} (hA : 1 < A)
    (hu : 0 < u) (hu₁ : u < 1) (hv : 0 < v) (hvA : v < A)
    (hmatch : leftLevel A u = rightLevel A v) :
    1 < v/u ∧ v/u < A := by
  have hA₀ : 0<A := by linarith
  have huA : u<A := hu₁.trans hA
  have hAvA := mul_level_lt hA₀ le_rfl hu.le hu₁
  have hAv₀ : 0 ≤ A*u := mul_nonneg hA₀.le hu.le
  have hm := rightLevel_strictMono hA₀
  have ha := levelDifference_one_neg hA hu hu₁
  have hb := levelDifference_A_pos hA hu hu₁
  dsimp only [levelDifference] at ha hb
  rw [hmatch, one_mul] at ha
  rw [hmatch] at hb
  have huv : u < v := by
    by_contra! h
    exact (not_lt_of_ge (hm.monotoneOn ⟨hv.le,hvA⟩ ⟨hu.le,huA⟩ h)) (sub_neg.mp ha)
  have hvu : v < A*u := by
    by_contra! h
    exact (not_lt_of_ge (hm.monotoneOn ⟨hAv₀,hAvA⟩ ⟨hv.le,hvA⟩ h)) (sub_pos.mp hb)
  exact ⟨(lt_div_iff₀ hu).2 (by simpa using huv),(div_lt_iff₀ hu).2 hvu⟩

theorem levelDifference_negative_after_zero {A r u v : ℝ} (hA : 1 < A)
    (hr : 1 < r) (hrA : r < A) (hu : 0 < u) (huv : u < v) (hv₁ : v < 1)
    (hzero : levelDifference A r u = 0) : levelDifference A r v < 0 := by
  have hA₀ : 0 < A := by linarith
  have hr₀ : 0 < r := by linarith
  have hc : 0 < (A-1)*r := mul_pos (sub_pos.mpr hA) hr₀
  have hlin : A*(r-1)-(A-1)*r*u < 0 := by
    by_contra! hn
    have hmono : StrictMonoOn (levelDifference A r) (Icc 0 u) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · apply (levelDifference_continuous hA₀ hr₀.le hrA.le).mono
        intro w hw
        exact ⟨hw.1,hw.2.trans_lt (huv.trans hv₁)⟩
      · intro w hw
        rw [interior_Icc] at hw
        have hw₁ := hw.2.trans (huv.trans hv₁)
        apply (levelDifference_deriv_sign hA₀ hr₀.le hw.1 hw₁
          (mul_level_lt hA₀ hrA.le hw.1.le hw₁)).1.mpr
        linarith only [hn,mul_lt_mul_of_pos_left hw.2 hc]
    have hlt := hmono (show (0 : ℝ) ∈ Icc 0 u from ⟨le_rfl,hu.le⟩)
      (show u ∈ Icc 0 u from ⟨hu.le,le_rfl⟩) hu
    simp [levelDifference_zero,hzero] at hlt
  have hanti : StrictAntiOn (levelDifference A r) (Icc u v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · apply (levelDifference_continuous hA₀ hr₀.le hrA.le).mono
      intro w hw
      exact ⟨hu.le.trans hw.1,hw.2.trans_lt hv₁⟩
    · intro w hw
      rw [interior_Icc] at hw
      have hw₀ := hu.trans hw.1
      have hw₁ := hw.2.trans hv₁
      apply (levelDifference_deriv_sign hA₀ hr₀.le hw₀ hw₁
        (mul_level_lt hA₀ hrA.le hw₀.le hw₁)).2.mpr
      linarith only [hlin,mul_lt_mul_of_pos_left hw.1 hc]
  simpa [hzero] using hanti ⟨le_rfl,huv.le⟩ ⟨huv.le,le_rfl⟩ huv

theorem matched_slope_strict {A u₁ u₂ v₁ v₂ : ℝ} (hA : 1 < A)
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hu₂ : u₂ < 1)
    (hv₁ : 0 < v₁) (hv₁A : v₁ < A) (hv₂ : 0 < v₂) (hv₂A : v₂ < A)
    (h₁ : leftLevel A u₁ = rightLevel A v₁) (h₂ : leftLevel A u₂ = rightLevel A v₂) :
    v₁/u₁ < v₂/u₂ := by
  let r := v₁/u₁
  have hA₀ : 0 < A := by linarith
  have hr := matched_slope_bound hA hu₁ (hu.trans hu₂) hv₁ hv₁A h₁
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r*u₁ = v₁ := div_mul_cancel₀ v₁ hu₁.ne'
  have hz : levelDifference A r u₁ = 0 := by
    simp [levelDifference,hr₁,h₁]
  have hneg := levelDifference_negative_after_zero hA hr.1 hr.2 hu₁ hu hu₂ hz
  have hR : rightLevel A (r*u₂) < rightLevel A v₂ := by
    dsimp only [levelDifference] at hneg
    exact h₂ ▸ sub_neg.mp hneg
  have hu₂₀ := hu₁.trans hu
  have hlt : r*u₂ < v₂ := by
    by_contra! h
    have hh := (rightLevel_strictMono hA₀).monotoneOn ⟨hv₂.le,hv₂A⟩
      ⟨mul_nonneg hr₀.le hu₂₀.le,mul_level_lt hA₀ hr.2.le hu₂₀.le hu₂⟩ h
    exact (not_lt_of_ge hh) hR
  exact (lt_div_iff₀ hu₂₀).2 hlt

#print axioms matched_slope_bound
#print axioms levelDifference_negative_after_zero
#print axioms matched_slope_strict
end
end BetaTails
