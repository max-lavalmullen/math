import MathProofs.OrderValueRareExactPanel

namespace OrderValue
open MeasureTheory
noncomputable section

/-- Finite exact replacement of the middle offer preserves both
optimal stopping values and any three additional stage thresholds. -/
theorem integral_middle_exact_stage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ x, 0≤Y x)
    (F J : ℝ → ℝ) (a b : ℝ) :
    ∃ n : ℕ, ∃ X : Law n,
      stop X 0=integralStage P Y 0 ∧
      stop X a=integralStage P Y a ∧
      stop X b=integralStage P Y b ∧
      stop X ((a+b)/2)=integralStage P Y ((a+b)/2) ∧
      hF F (stop X) J=hF F (integralStage P Y) J ∧
      rF F (stop X) J=rF F (integralStage P Y) J := by
  let t : Fin 9 → ℝ := ![0,a,b,(a+b)/2,J 0,F 0,pairF J F,pairF F J,avgF J F]
  obtain ⟨n,X,E⟩ := integral_stage_exact_panel P Y hy iy py t
  have e0 : stop X 0=integralStage P Y 0 := E 0
  have e1 : stop X a=integralStage P Y a := E 1
  have e2 : stop X b=integralStage P Y b := E 2
  have e3 : stop X ((a+b)/2)=integralStage P Y ((a+b)/2) := E 3
  have e4 : stop X (J 0)=integralStage P Y (J 0) := E 4
  have e5 : stop X (F 0)=integralStage P Y (F 0) := E 5
  have e6 : stop X (pairF J F)=integralStage P Y (pairF J F) := E 6
  have e7 : stop X (pairF F J)=integralStage P Y (pairF F J) := E 7
  have e8 : stop X (avgF J F)=integralStage P Y (avgF J F) := E 8
  refine ⟨n,X,e0,e1,e2,e3,?_,?_⟩
  · unfold hF
    rw [e8]
    simp only [avgF,pairF,e0,e4,e5]
  · unfold rF
    rw [e6,e7]
    simp only [pairF,e0,e4,e5]

#print axioms integral_middle_exact_stage
end
end OrderValue
