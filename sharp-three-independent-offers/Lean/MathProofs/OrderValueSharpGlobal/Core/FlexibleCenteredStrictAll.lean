import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredNonattainment
import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredGlobalAE

namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

theorem ordered_mixed_strict_flexible {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hR : 0<R3 X Y Z) (root : FlexibleCoverBox unit) :
    (4/(4+exactK))*R3 X Y Z < H3 X Y Z := by
  have hc : 0<mu Z := by linarith only [r3_le_μsum X Y Z,hR,hab,hbc]
  have hk : 0<exactK := (by norm_num : (0:ℝ)<1769950275/10000000000).trans_le candidate_k_interval.1
  exact scaled_nonattainment_of_mixed_cover_flexible X Y Z hab hbc hc hk root

theorem all_mixed_strict_flexible {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hR : 0<R3 X Y Z) (root : FlexibleCoverBox unit) :
    (4/(4+exactK))*R3 X Y Z < H3 X Y Z := by
  have swap₁ := (hr3_swap X Y Z).1
  have swap₂ := (hr3_swap X Y Z).2
  rcases le_total (mu X) (mu Y) with xy | yx
  · rcases le_total (mu Y) (mu Z) with yz | zy
    · exact ordered_mixed_strict_flexible X Y Z xy yz hR root
    · rcases le_total (mu X) (mu Z) with xz | zx
      · rw [swap₂.2] at hR
        rw [swap₂.1,swap₂.2]; exact ordered_mixed_strict_flexible X Z Y xz zy hR root
      · rw [swap₂.2,(hr3_swap X Z Y).1.2] at hR
        rw [swap₂.1,swap₂.2, (hr3_swap X Z Y).1.1, (hr3_swap X Z Y).1.2]
        exact ordered_mixed_strict_flexible Z X Y zx xy hR root
  · rcases le_total (mu X) (mu Z) with xz | zx
    · rw [swap₁.2] at hR
      rw [swap₁.1,swap₁.2]; exact ordered_mixed_strict_flexible Y X Z yx xz hR root
    · rcases le_total (mu Y) (mu Z) with yz | zy
      · rw [swap₁.2,(hr3_swap Y X Z).2.2] at hR
        rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2]
        exact ordered_mixed_strict_flexible Y Z X yz zx hR root
      · rw [swap₁.2,(hr3_swap Y X Z).2.2,(hr3_swap Y Z X).1.2] at hR
        rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2,
          (hr3_swap Y Z X).1.1,(hr3_swap Y Z X).1.2]
        exact ordered_mixed_strict_flexible Z Y X zy yx hR root

theorem integral_mixed_strict_ae_flexible (root : FlexibleCoverBox unit)
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (hR : 0<rF (integralStage P X) (integralStage Q Y) (integralStage S Z)) :
    ((267+4*Real.sqrt 102)/321)*rF (integralStage P X) (integralStage Q Y) (integralStage S Z) <
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  obtain ⟨A,B,C,_,_,_,H,R⟩ := integral_three_exact_four_point_ae P Q S X Y Z hx hy hz ix iy iz px py pz
  rw [←H,←R,hF_stop,rF_stop,hiddenThree_value,revealedThree_value,←sharp_candidate_retention_constant]
  rw [←R,rF_stop,revealedThree_value] at hR
  exact all_mixed_strict_flexible A B C hR root

#print axioms ordered_mixed_strict_flexible
#print axioms all_mixed_strict_flexible
#print axioms integral_mixed_strict_ae_flexible
end
end SharpIntervals
