import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredScale
import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredStrict
import MathProofs.OrderValueZeroOffer
import MathProofs.OrderValueObservableTransfer

namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

theorem scaled_nonattainment_of_mixed_cover_flexible {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : 0<mu Z) (hk : 0<exactK)
    (root : FlexibleCoverBox unit) :
    (4/(4+exactK))*R3 X Y Z < H3 X Y Z := by
  rcases (mu_nonneg X).eq_or_lt with H | H
  · have e : H3 X Y Z = R3 X Y Z :=
      (hr3_swap X Y Z).1.1.trans ((hr3_swap Y X Z).2.1.trans
      ((zero_offer_no_order_gain Y Z X H.symm).trans
      ((hr3_swap Y X Z).2.2.symm.trans (hr3_swap X Y Z).1.2.symm)))
    have F : (4/(4+exactK):ℝ)<1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have HH := hc.trans_le (OrderValue.hidden_ge_last_mean X Y Z)
    rw [←e]
    simpa using mul_lt_mul_of_pos_right F HH
  · let s := (mu Z)⁻¹
    have hs : 0<s := inv_pos.mpr hc
    have E : s*mu Z=1 := inv_mul_cancel₀ hc.ne'
    have T := normalized_strict_positive_mean_of_mixed_cover_flexible
      (scaleLaw s hs.le X) (scaleLaw s hs.le Y) (scaleLaw s hs.le Z)
      (by rw [mu_scale]; exact mul_pos hs H)
      (by simpa only [mu_scale] using mul_le_mul_of_nonneg_left hab hs.le)
      (by simpa only [mu_scale] using mul_le_mul_of_nonneg_left hbc hs.le)
      (by rw [mu_scale,E]) root
    rw [h3_scale,r3_scale] at T
    apply lt_of_mul_lt_mul_left _ hs.le
    rwa [←mul_left_comm]

theorem integral_nonattainment_of_mixed_cover_flexible
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (hk : 0<exactK) (root : FlexibleCoverBox unit) :
    let F := integralStage P X
    let G := integralStage Q Y
    let J := integralStage S Z
    F 0 ≤ G 0 → G 0 ≤ J 0 → 0 < J 0 → (4/(4+exactK))*rF F G J < hF F G J := by
  exact integral_observable_transfer P Q S X Y Z hx hy hz ix iy iz px py pz
    (fun a b c _ H R => a≤b → b≤c → 0<c → (4/(4+exactK))*R<H)
    (fun A B C h₁ h₂ h₃ => scaled_nonattainment_of_mixed_cover_flexible A B C h₁ h₂ h₃ hk root)

#print axioms scaled_nonattainment_of_mixed_cover_flexible
#print axioms integral_nonattainment_of_mixed_cover_flexible
end
end SharpIntervals
