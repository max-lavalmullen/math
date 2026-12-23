import MathProofs.SequentialGaussianSaddleArbitraryPrior
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem twoPointPrior_parameters_of_eq {b b' w w' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (hw : w ∈ Ioo (0:ℝ) 1) (hw' : w' ∈ Ioo (0:ℝ) 1)
    (h : twoPointPrior b' w' = twoPointPrior b w) : b'=b ∧ w'=w := by
  have he := congrArg (fun μ : Measure ℝ ↦ μ {b'}) h
  have hbe : b'=b := by
    by_contra hn
    have he' : ENNReal.ofReal w' = 0 := by
      simpa [twoPointPrior, Measure.dirac_apply' _ (measurableSet_singleton _),
        hb'.ne, Ne.symm hb'.ne', Ne.symm hn, hn] using he
    exact (ENNReal.ofReal_pos.mpr hw'.1).ne' he'
  subst b'
  have he' : ENNReal.ofReal w' = ENNReal.ofReal w := by
    simpa [twoPointPrior, Measure.dirac_apply' _ (measurableSet_singleton _), hb.ne, hb.ne'] using he
  exact ⟨rfl, (ENNReal.ofReal_eq_ofReal_iff hw'.1.le hw.1.le).mp he'⟩

/-- Uniform certification of the risk geometry makes profile monotonicity
unnecessary for uniqueness. Each putative root is already a uniquely
optimal prior when tested against its own Bayes forecast. -/
theorem gaussian_roots_unique_of_uniform_shape {B W : Set ℝ}
    (hB : ∀ b ∈ B, 0 < b) (hW : W ⊆ Ioo (0:ℝ) 1)
    (hshape : ∀ b ∈ B, ∀ w ∈ W, rootEquations b w →
      ∀ a ≥ 0, a ≠ 0 → a ≠ b → J a b w < J 0 b w)
    {b w b' w' : ℝ} (hb : b ∈ B) (hw : w ∈ W) (hb' : b' ∈ B) (hw' : w' ∈ W)
    (hroot : rootEquations b w) (hroot' : rootEquations b' w') : b'=b ∧ w'=w := by
  have hmake (c u : ℝ) (hc : c ∈ B) (hu : u ∈ W) (hr : rootEquations c u) :
      ∀ μ, isGaussianOptimalPrior μ ↔ μ = twoPointPrior c u := by
    have hs := hshape c hc u hu hr
    apply gaussianOptimalPrior_unique_of_contact_design (hB c hc) (hW hu) hr.1 ?_ hs
    intro a ha
    by_cases h₀ : a = 0
    · simp [h₀]
    by_cases h₁ : a = c
    · simpa only [h₁] using hr.1.le
    exact (hs a ha h₀ h₁).le
  have ho := (hmake b' w' hb' hw' hroot' _).mpr rfl
  exact twoPointPrior_parameters_of_eq (hB b hb) (hB b' hb')
    (hW hw) (hW hw') ((hmake b w hb hw hroot _).mp ho)

#print axioms gaussian_roots_unique_of_uniform_shape

end
end MathProofs.SequentialRobustLearning
