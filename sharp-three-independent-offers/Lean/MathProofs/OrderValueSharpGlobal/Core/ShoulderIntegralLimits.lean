import MathProofs.OrderValueSharpGlobal.Core.ShoulderLimits
import MathProofs.OrderValueThreeFourPoint
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

/-- Exact limiting means for arbitrary normalized integrable sequences. -/
theorem normalized_integrable_shoulder_mean_limits
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : ℕ→Ω→ℝ) (Y : ℕ→Ξ→ℝ) (Z : ℕ→Γ→ℝ)
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i)) (hz : ∀ i, Measurable (Z i))
    (ix : ∀ i, Integrable (X i) P) (iy : ∀ i, Integrable (Y i) Q) (iz : ∀ i, Integrable (Z i) S)
    (px : ∀ i, ∀ᵐ x ∂P, 0≤X i x) (py : ∀ i, ∀ᵐ y ∂Q, 0≤Y i y) (pz : ∀ i, ∀ᵐ z ∂S, 0≤Z i z)
    (hab : ∀ i, integralStage P (X i) 0 ≤ integralStage Q (Y i) 0)
    (hbc : ∀ i, integralStage Q (Y i) 0 ≤ integralStage S (Z i) 0)
    (hc : ∀ i, integralStage S (Z i) 0=1)
    (hR : ∀ i, 0<rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
    (root : FlexibleCoverBox unit)
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321))) :
    Tendsto (fun i => integralStage P (X i) 0) atTop (𝓝 optimalA) ∧
      Tendsto (fun i => integralStage Q (Y i) 0) atTop (𝓝 (1-optimalA/2)) := by
  choose A B C am bm cm H R using fun i => integral_three_exact_four_point_ae P Q S
    (X i) (Y i) (Z i) (hx i) (hy i) (hz i) (ix i) (iy i) (iz i) (px i) (py i) (pz i)
  have Hv (i : ℕ) : H3 (A i) (B i) (C i)=hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)) := by
    simpa only [hF_stop,hiddenThree_value] using H i
  have Rv (i : ℕ) : R3 (A i) (B i) (C i)=rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)) := by
    simpa only [rF_stop,revealedThree_value] using R i
  have ab (i : ℕ) : mu (A i)≤mu (B i) := by rw [am i,bm i]; exact hab i
  have bc (i : ℕ) : mu (B i)≤mu (C i) := by rw [bm i,cm i]; exact hbc i
  have c1 (i : ℕ) : mu (C i)=1 := (cm i).trans (hc i)
  have rpos (i : ℕ) : 0<R3 (A i) (B i) (C i) := by rw [Rv i]; exact hR i
  have lim' : Tendsto (fun i => H3 (A i) (B i) (C i)/R3 (A i) (B i) (C i))
    atTop (𝓝 ((267+4*Real.sqrt 102)/321)) := by
    convert lim using 1
    funext i
    rw [Hv i,Rv i]
  have F := normalized_finite_shoulder_mean_limits A B C ab bc c1 rpos root lim'
  constructor
  · convert F.1 using 1
    funext i
    exact (am i).symm
  · convert F.2 using 1
    funext i
    exact (bm i).symm

#print axioms normalized_integrable_shoulder_mean_limits
end
end SharpIntervals
