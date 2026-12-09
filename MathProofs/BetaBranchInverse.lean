import MathProofs.BetaBranchRatio

/-! Existence and uniqueness of both real level branches, with the strict
matched-ratio comparison independent of choosing a method to invert them. -/
namespace BetaTails
open Set

noncomputable section

theorem leftLevel_zero (A : ℝ) : leftLevel A 0 = 0 := by simp [leftLevel]
theorem rightLevel_zero (A : ℝ) : rightLevel A 0 = 0 := by simp [rightLevel]

theorem leftLevel_unbounded {A : ℝ} (hA : 0 < A) {s : ℝ} (hs : 0 ≤ s) :
    ∃ u ∈ Ioo (0 : ℝ) 1, s < leftLevel A u := by
  let C := s + A * Real.log (1+1/A) + 1
  have hc : 0 < C := by
    have hv : 0 ≤ Real.log (1+1/A) := Real.log_nonneg (le_add_of_nonneg_right (one_div_nonneg.mpr hA.le))
    dsimp [C]
    linarith only [hs,mul_nonneg hA.le hv]
  let u := 1 - Real.exp (-C)
  have hu₀ : 0 < u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hu₁ : u < 1 := sub_lt_self _ (Real.exp_pos _)
  refine ⟨u,⟨hu₀,hu₁⟩,?_⟩
  have hv : Real.log (1+u/A) ≤ Real.log (1+1/A) := by
    apply Real.log_le_log
    · exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hu₀.le hA.le)
    · exact add_le_add_left (div_le_div_of_nonneg_right hu₁.le hA.le) _
  have hlog : Real.log (1-u) = -C := by simp [u]
  rw [leftLevel,hlog]
  dsimp [C]
  linarith only [mul_le_mul_of_nonneg_left hv hA.le]

theorem rightLevel_unbounded {A : ℝ} (hA : 0 < A) {s : ℝ} (hs : 0 ≤ s) :
    ∃ v ∈ Ioo (0 : ℝ) A, s < rightLevel A v := by
  let C := (s + Real.log (1+A) + 1)/A
  have hc : 0 < C := by
    have hv : 0 ≤ Real.log (1+A) := Real.log_nonneg (le_add_of_nonneg_right hA.le)
    exact div_pos (by linarith) hA
  let v := A * (1 - Real.exp (-C))
  have hv₀ : 0 < v := mul_pos hA (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)))
  have hvA : v < A := by
    dsimp [v]
    have H := mul_lt_mul_of_pos_left (sub_lt_self 1 (Real.exp_pos (-C))) hA
    simpa using H
  refine ⟨v,⟨hv₀,hvA⟩,?_⟩
  have hlog : Real.log (1-v/A) = -C := by
    have he : 1-v/A = Real.exp (-C) := by dsimp [v]; field_simp <;> ring
    rw [he,Real.log_exp]
  have hv : Real.log (1+v) ≤ Real.log (1+A) :=
    Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one hv₀.le) (by linarith)
  rw [rightLevel,hlog]
  have he : A*C = s + Real.log (1+A) + 1 := by
    dsimp [C]
    field_simp
  linarith only [he,hv]

theorem leftLevel_existsUnique {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    ∃! u : ℝ, u ∈ Ioo 0 1 ∧ leftLevel A u = s := by
  obtain ⟨b,hb,hbs⟩ := leftLevel_unbounded hA hs.le
  have hcont : ContinuousOn (leftLevel A) (Icc 0 b) := by
    intro u hu
    exact (hasDerivAt_leftLevel hA hu.1 (hu.2.trans_lt hb.2)).continuousAt.continuousWithinAt
  have hsi : s ∈ Icc (leftLevel A 0) (leftLevel A b) := by
    exact ⟨by simpa [leftLevel_zero] using hs.le,hbs.le⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hb.1.le hcont hsi
  have hu₀ : 0 < u := by
    by_contra! ht
    have hh := le_antisymm ht hu.1
    exact hs.ne' (by simpa [hh,leftLevel_zero] using he.symm)
  have hu₁ := hu.2.trans_lt hb.2
  refine ⟨u,⟨⟨hu₀,hu₁⟩,he⟩,?_⟩
  rintro w ⟨hw,hwE⟩
  exact (leftLevel_strictMono hA).injOn ⟨hw.1.le,hw.2⟩ ⟨hu₀.le,hu₁⟩ (hwE.trans he.symm)

theorem rightLevel_existsUnique {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    ∃! v : ℝ, v ∈ Ioo 0 A ∧ rightLevel A v = s := by
  obtain ⟨b,hb,hbs⟩ := rightLevel_unbounded hA hs.le
  have hcont : ContinuousOn (rightLevel A) (Icc 0 b) := by
    intro v hv
    exact (hasDerivAt_rightLevel hA hv.1 (hv.2.trans_lt hb.2)).continuousAt.continuousWithinAt
  have hsi : s ∈ Icc (rightLevel A 0) (rightLevel A b) := by
    exact ⟨by simpa [rightLevel_zero] using hs.le,hbs.le⟩
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hb.1.le hcont hsi
  have hv₀ : 0 < v := by
    by_contra! ht
    have hh := le_antisymm ht hv.1
    exact hs.ne' (by simpa [hh,rightLevel_zero] using he.symm)
  have hvA := hv.2.trans_lt hb.2
  refine ⟨v,⟨⟨hv₀,hvA⟩,he⟩,?_⟩
  rintro w ⟨hw,hwE⟩
  exact (rightLevel_strictMono hA).injOn ⟨hw.1.le,hw.2⟩ ⟨hv₀.le,hvA⟩ (hwE.trans he.symm)

theorem matched_ratio_symmetric {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h : leftLevel 1 u = rightLevel 1 v) : v/u = 1 := by
  have hLR (x : ℝ) : leftLevel 1 x = rightLevel 1 x := by
    simp [leftLevel,rightLevel,sub_eq_add_neg,add_comm]
  have he := (rightLevel_strictMono zero_lt_one).injOn
    (show u ∈ Ico (0 : ℝ) 1 from ⟨hu.1.le,hu.2⟩)
    (show v ∈ Ico (0 : ℝ) 1 from ⟨hv.1.le,hv.2⟩) ((hLR u).symm.trans h)
  rw [he]
  exact div_self (ne_of_gt hv.1)

#print axioms leftLevel_existsUnique
#print axioms rightLevel_existsUnique
#print axioms matched_ratio_symmetric
end
end BetaTails
