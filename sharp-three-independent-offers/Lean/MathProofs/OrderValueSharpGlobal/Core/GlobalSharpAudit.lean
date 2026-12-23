import MathProofs.OrderValueSharpGlobal.Joins.FlexibleAggregate00000_110435
import MathProofs.OrderValueSharpGlobal.Core.FlexibleSharpIntegralGLB
import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredIntegral
import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralLimits
import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralConcentration
import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralEscape
import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralTest
import MathProofs.OrderValueSharpGlobal.Core.ShoulderFiveStatistics
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

/-- The frozen root region is literally the entire unit cube. -/
theorem root_unit_literal :
    unit = ![⟨0,1099511627776⟩,⟨0,1099511627776⟩,⟨0,1099511627776⟩,⟨0,1099511627776⟩,
      ⟨0,1099511627776⟩,⟨0,1099511627776⟩,⟨0,1099511627776⟩,⟨0,1099511627776⟩] := by
  funext i
  fin_cases i <;> rfl

/-- Global coverage, proved by the complete, kernel-checked dyadic partition. -/
theorem global_sharp_root : FlexibleCoverBox unit := by
  rw [root_unit_literal]
  exact FrozenFlexibleAggregate.joined_r
theorem final_finite_glb : IsGLB finiteOrderRatios optRetain :=
  finite_order_ratio_glb_of_mixed_cover_flexible global_sharp_root
theorem final_finite_nonattainment : optRetain ∉ finiteOrderRatios :=
  finite_order_infimum_not_attained_flexible global_sharp_root
theorem final_integrable_glb : IsGLB integralOrderRatios optRetain :=
  integral_order_ratio_glb_of_mixed_cover_flexible global_sharp_root
theorem final_integrable_nonattainment : optRetain ∉ integralOrderRatios :=
  integral_order_infimum_not_attained_flexible global_sharp_root
theorem final_integrable_stability
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z) :
    let F := integralStage P X
    let G := integralStage Q Y
    let J := integralStage S Z
    F 0 ≤ G 0 → G 0 ≤ J 0 → 0 < J 0 →
    (4/(4+exactK))*rF F G J +
      (((1:ℝ)/2^40)/(12+3*exactK)) *
        stableObservable optimalA (F 0) (G 0) (J 0) (crossCaps F G J) ≤ hF F G J :=
  integral_stability_of_mixed_cover_flexible P Q S X Y Z hx hy hz ix iy iz px py pz global_sharp_root


theorem final_middle_mean_stability {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1)
    (near : -(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z)) <
      ((1:ℝ)/2^40)*(1/25)^2) :
    |mu Y-(1-mu X/2)| ≤
      2*(5*(2:ℝ)^40+1)*(-(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z))) :=
  shoulder_near_optimal X Y Z hab hbc hc global_sharp_root near

theorem final_integrable_middle_mean_stability
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    :
    let F := integralStage P X
    let G := integralStage Q Y
    let J := integralStage S Z
    let delta := -(12*(rF F G J-hF F G J)-exactK*(3*hF F G J))
    F 0≤G 0 → G 0≤J 0 → J 0=1 → delta < ((1:ℝ)/2^40)*(1/25)^2 →
    |G 0-(1-F 0/2)|≤2*(5*(2:ℝ)^40+1)*delta :=
  integral_shoulder_near_optimal P Q S X Y Z hx hy hz ix iy iz px py pz global_sharp_root

theorem final_finite_mean_limits {n m k : ℕ→ℕ}
    (X : (i : ℕ)→Law (n i)) (Y : (i : ℕ)→Law (m i)) (Z : (i : ℕ)→Law (k i))
    (hab : ∀ i, mu (X i)≤mu (Y i)) (hbc : ∀ i, mu (Y i)≤mu (Z i))
    (hc : ∀ i, mu (Z i)=1) (hR : ∀ i, 0<R3 (X i) (Y i) (Z i))
    (lim : Tendsto (fun i => H3 (X i) (Y i) (Z i)/R3 (X i) (Y i) (Z i))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321))) :
    Tendsto (fun i => mu (X i)) atTop (𝓝 optimalA) ∧
    Tendsto (fun i => mu (Y i)) atTop (𝓝 (1-optimalA/2)) :=
  normalized_finite_shoulder_mean_limits X Y Z hab hbc hc hR global_sharp_root lim

theorem final_integrable_mean_limits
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
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321))) :
    Tendsto (fun i => integralStage P (X i) 0) atTop (𝓝 optimalA) ∧
      Tendsto (fun i => integralStage Q (Y i) 0) atTop (𝓝 (1-optimalA/2)) :=
  normalized_integrable_shoulder_mean_limits P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR global_sharp_root lim

theorem final_integrable_highest_l1
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (hab : integralStage P X 0 ≤ integralStage Q Y 0)
    (hbc : integralStage Q Y 0 ≤ integralStage S Z 0)
    (hc : integralStage S Z 0=1)
    (near : -(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z))) <
      ((1:ℝ)/2^40)*(1/25)^2) :
    (∫ z,|Z z-1| ∂S)≤(541*(2:ℝ)^40+124)*
      (-(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z)))) := by
  rw [integral_shoulder_abs_deviation S Z iz pz hc]
  exact integral_shoulder_highest_stage P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc global_sharp_root near

theorem final_integrable_lowest_truncated
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    :
    let F:=integralStage P X
    let G:=integralStage Q Y
    let J:=integralStage S Z
    let delta:=-(12*(rF F G J-hF F G J)-exactK*(3*hF F G J))
    F 0≤G 0 → G 0≤J 0 → J 0=1 → (∫ x,min (X x) 1 ∂P)≤(2:ℝ)^40*delta := by
  dsimp only
  intro ab bc hc
  rw [integral_truncation_identity P X ix px]
  exact integral_shoulder_lowest_truncated P Q S X Y Z hx hy hz ix iy iz px py pz global_sharp_root ab bc hc

theorem final_integrable_middle_test
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (hab : integralStage P X 0 ≤ integralStage Q Y 0)
    (hbc : integralStage Q Y 0 ≤ integralStage S Z 0)
    (hc : integralStage S Z 0=1)
    (near : -(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z))) <
      ((1:ℝ)/2^40)*(1/25)^2) (f : ℝ→ℝ) (lip : ∀ s t, |f s-f t|≤|s-t|) :
    let a:=integralStage P X 0
    let b:=integralStage Q Y 0
    let c:=1+a/2
    let q:=(b-a)/(c-a)
    |(∫ y,f (Y y) ∂Q)-((1-q)*f a+q*f c)| ≤
      2*(789*(2:ℝ)^40+180)*
      (-(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z)))) :=
  integral_shoulder_middle_test P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc global_sharp_root near f lip

theorem final_integrable_joint_quantitative
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω→ℝ) (Y : Ξ→ℝ) (Z : Γ→ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (hab : integralStage P X 0 ≤ integralStage Q Y 0)
    (hbc : integralStage Q Y 0 ≤ integralStage S Z 0)
    (hc : integralStage S Z 0=1)
    (near : -(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z))) <
      ((1:ℝ)/2^40)*(1/25)^2)
    (f : ℝ→ℝ→ℝ→ℝ)
    (fx : ∀ s t y z, |f s y z-f t y z|≤|s-t|)
    (fy : ∀ x s t z, |f x s z-f x t z|≤|s-t|)
    (fz : ∀ x y s t, |f x y s-f x y t|≤|s-t|)
    (fb : ∀ x y z, |f x y z|≤1) :
    let a:=integralStage P X 0
    let b:=integralStage Q Y 0
    let c:=1+a/2
    let q:=(b-a)/(c-a)
    let delta:=-(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z)))
    |(∫ x, (∫ y,(∫ z,f (X x) (Y y) (Z z) ∂S) ∂Q) ∂P)-
        ((1-q)*f 0 a 1+q*f 0 c 1)|≤(2121*(2:ℝ)^40+484)*delta :=
  integral_shoulder_joint_quantitative P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc global_sharp_root near f fx fy fz fb

theorem final_integrable_tail_limits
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
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321))) :
    (∀ T>0, Tendsto (fun i => shoulderTailProb P (X i) T) atTop (𝓝 0)) ∧
    (∀ T≥1, Tendsto (fun i => shoulderTailMean P (X i) T) atTop (𝓝 optimalA)) :=
  normalized_integrable_shoulder_tail_limits P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR global_sharp_root lim

theorem final_integrable_joint_limit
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
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321)))
    (f : ℝ→ℝ→ℝ→ℝ)
    (fx : ∀ s t y z, |f s y z-f t y z|≤|s-t|)
    (fy : ∀ x s t z, |f x s z-f x t z|≤|s-t|)
    (fz : ∀ x y s t, |f x y s-f x y t|≤|s-t|)
    (fb : ∀ x y z, |f x y z|≤1) :
    Tendsto (fun i => ∫ x, (∫ y,(∫ z,f (X i x) (Y i y) (Z i z) ∂S) ∂Q) ∂P)
      atTop (𝓝 ((1-shoulderQStar)*f 0 optimalA 1+shoulderQStar*f 0 (1+optimalA/2) 1)) :=
  normalized_integrable_shoulder_joint_limit P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR global_sharp_root lim f fx fy fz fb

theorem final_integrable_stoploss_iff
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
    :
    Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321)) ↔
    (∀ t≥0, Tendsto (fun i => integralStage P (X i) t) atTop (𝓝 (shoulderF t))) ∧
    (∀ t≥0, Tendsto (fun i => integralStage Q (Y i) t) atTop (𝓝 (shoulderG t))) ∧
    (∀ t≥0, Tendsto (fun i => integralStage S (Z i) t) atTop (𝓝 (shoulderJ t))) :=
  normalized_integrable_shoulder_stoploss_iff P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR global_sharp_root

theorem final_integrable_five_statistics_iff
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
    :
    Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321)) ↔
    Tendsto (fun i => integralStage P (X i) 0) atTop (𝓝 optimalA) ∧
    Tendsto (fun i => integralStage Q (Y i) 0) atTop (𝓝 shoulderBStar) ∧
    Tendsto (fun i => ∫ x,min (X i x) 1 ∂P) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ y,min |Y i y-optimalA| |Y i y-shoulderCStar| ∂Q) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ z,|Z i z-1| ∂S) atTop (𝓝 0) :=
  normalized_integrable_shoulder_five_statistics_iff P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR global_sharp_root

#print axioms root_unit_literal
#print axioms global_sharp_root
#print axioms final_finite_glb
#print axioms final_finite_nonattainment
#print axioms final_integrable_glb
#print axioms final_integrable_nonattainment
#print axioms final_integrable_stability
#print axioms final_middle_mean_stability
#print axioms final_integrable_middle_mean_stability
#print axioms final_finite_mean_limits
#print axioms final_integrable_mean_limits
#print axioms final_integrable_highest_l1
#print axioms final_integrable_lowest_truncated
#print axioms final_integrable_middle_test
#print axioms final_integrable_joint_quantitative
#print axioms final_integrable_tail_limits
#print axioms final_integrable_joint_limit
#print axioms final_integrable_stoploss_iff
#print axioms final_integrable_five_statistics_iff
end
end SharpIntervals
