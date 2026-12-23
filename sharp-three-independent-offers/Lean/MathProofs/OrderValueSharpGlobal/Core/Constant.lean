import MathProofs.OrderValueSharpGlobal.Core.LocalIntervalBase
namespace OrderValue

theorem sharp_candidate_retention_constant :
    (4 : ℝ)/(4+(200-16*Real.sqrt 102)/217) = (267+4*Real.sqrt 102)/321 := by
  rw [← candidate_k_eq]
  have hz : (267+4*Real.sqrt 102 : ℝ) ≠ 0 := by positivity
  have HR : 0 < (267+4*Real.sqrt 102 : ℝ)/321 := by positivity
  set r : ℝ := (267+4*Real.sqrt 102)/321
  have h : (4 : ℝ)+4*(1-r)/r=4/r := by field_simp [HR.ne']; ring
  rw [h]
  field_simp [HR.ne']
  <;> ring

#print axioms sharp_candidate_retention_constant
end OrderValue
