import MathProofs.SequentialRobustLearning

/-! At a positive normalized date, the one-date Gaussian strength
coordinate is a bijective rescaling of the same entire parameter space. -/
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def gaussianRiskDate (s a : ℝ) (d : ℝ → ℝ) : ℝ :=
  ∫ z, gaussianMarginal a s z * (gaussianOracle a s z-d z)^2

theorem gaussianRiskDate_scaled {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (d : ℝ → ℝ) :
    gaussianRiskDate s a d = gaussianTerminalRisk (a*Real.sqrt s) d := by
  unfold gaussianRiskDate gaussianTerminalRisk
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  unfold gaussianMarginal gaussianOracle
  rw [Real.sqrt_one,mul_one,mul_one,mul_pow,Real.sq_sqrt hs]

theorem gaussianRiskDate_image_eq_terminal {s : ℝ} (hs : 0 < s) (d : ℝ → ℝ) :
    (fun a ↦ gaussianRiskDate s a d) '' Ici 0 =
      (fun a ↦ gaussianTerminalRisk a d) '' Ici 0 := by
  ext v
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a*Real.sqrt s,mul_nonneg ha (Real.sqrt_nonneg _),(gaussianRiskDate_scaled hs.le a d).symm⟩
  · rintro ⟨a,ha,rfl⟩
    have hz := Real.sqrt_pos.2 hs
    refine ⟨a/Real.sqrt s,div_nonneg ha hz.le,?_⟩
    change gaussianRiskDate s (a/Real.sqrt s) d = gaussianTerminalRisk a d
    rw [gaussianRiskDate_scaled hs.le,div_mul_cancel₀ _ hz.ne']

#print axioms gaussianRiskDate_image_eq_terminal
end
end MathProofs.SequentialRobustLearning
