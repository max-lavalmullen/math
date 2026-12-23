import MathProofs.OrderValueSharpGlobal.Core.ShoulderConcentration
import MathProofs.OrderValueThreeExactIntegrable
import MathProofs.OrderValueRareShiftAENonneg
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section
theorem integral_three_exact_finite_with_high_stage
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ x, 0≤X x) (py : ∀ y, 0≤Y y) (pz : ∀ z, 0≤Z z) :
    ∃ n m k : ℕ, ∃ A : Law n, ∃ B : Law m, ∃ C : Law k,
      mu A=integralStage P X 0 ∧ mu B=integralStage Q Y 0 ∧ mu C=integralStage S Z 0 ∧
      stop C 1=integralStage S Z 1 ∧
      hF (stop A) (stop B) (stop C)=
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      rF (stop A) (stop B) (stop C)=
        rF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  let F := integralStage P X
  let G := integralStage Q Y
  let J := integralStage S Z
  obtain ⟨n,A,am,_,_,_,h1,r1⟩ := integral_middle_exact_stage P X hx ix px G J 0 0
  obtain ⟨m,B,bm,_,_,_,h2,r2⟩ := integral_middle_exact_stage Q Y hy iy py (stop A) J 0 0
  obtain ⟨k,C,cm,cOne,_,_,h3,r3⟩ := integral_middle_exact_stage S Z hz iz pz (stop A) (stop B) 1 1
  refine ⟨n,m,k,A,B,C,?_,?_,?_,cOne,?_,?_⟩
  · rwa [stop_zero_eq] at am
  · rwa [stop_zero_eq] at bm
  · rwa [stop_zero_eq] at cm
  · change _ = hF F G J
    calc
      _ = hF (stop A) (stop C) (stop B) := hF_swap23 _ _ _
      _ = hF (stop A) J (stop B) := h3
      _ = hF (stop A) (stop B) J := hF_swap23 _ _ _
      _ = hF (stop A) G J := h2
      _ = hF G (stop A) J := hF_swap12 _ _ _
      _ = hF G F J := h1
      _ = _ := hF_swap12 _ _ _
  · change _ = rF F G J
    calc
      _ = rF (stop A) (stop C) (stop B) := rF_swap23 _ _ _
      _ = rF (stop A) J (stop B) := r3
      _ = rF (stop A) (stop B) J := rF_swap23 _ _ _
      _ = rF (stop A) G J := r2
      _ = rF G (stop A) J := rF_swap12 _ _ _
      _ = rF G F J := r1
      _ = _ := rF_swap12 _ _ _


theorem integral_three_exact_finite_with_high_stage_ae
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z) :
    ∃ n m k : ℕ, ∃ A : Law n, ∃ B : Law m, ∃ C : Law k,
      mu A=integralStage P X 0 ∧ mu B=integralStage Q Y 0 ∧ mu C=integralStage S Z 0 ∧
      stop C 1=integralStage S Z 1 ∧
      hF (stop A) (stop B) (stop C)=hF (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      rF (stop A) (stop B) (stop C)=rF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  have H := integral_three_exact_finite_with_high_stage P Q S
    (fun x => max (X x) 0) (fun y => max (Y y) 0) (fun z => max (Z z) 0)
    (hx.max measurable_const) (hy.max measurable_const) (hz.max measurable_const)
    (integrable_stage_max P ix 0) (integrable_stage_max Q iy 0) (integrable_stage_max S iz 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
  rwa [integralStage_nonneg_version P X px,integralStage_nonneg_version Q Y py,
    integralStage_nonneg_version S Z pz] at H

/-- Exact reduction retains the third offer's stage at 1 as well as both
online values.  Thus its L1 concentration estimate transfers without limits. -/
theorem integral_shoulder_highest_stage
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
    (root : FlexibleCoverBox unit)
    (near : -(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z))) <
      ((1:ℝ)/2^40)*(1/25)^2) :
    2*(integralStage S Z 1-1)≤(541*(2:ℝ)^40+124)*
      (-(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z)))) := by
  obtain ⟨n,m,k,A,B,C,am,bm,cm,cOne,H,R⟩ := integral_three_exact_finite_with_high_stage_ae P Q S
    X Y Z hx hy hz ix iy iz px py pz
  rw [hF_stop,hiddenThree_value] at H
  rw [rF_stop,revealedThree_value] at R
  have ab : mu A≤mu B := by rw [am,bm]; exact hab
  have bc : mu B≤mu C := by rw [bm,cm]; exact hbc
  have c1 : mu C=1 := cm.trans hc
  rw [←H,←R] at near ⊢
  have Q := shoulder_highest_l1 A B C ab bc c1 root near
  rw [shoulder_abs_deviation C c1,cOne] at Q
  exact Q


theorem integral_shoulder_abs_deviation {Γ : Type*} [MeasurableSpace Γ]
    (S : Measure Γ) [IsProbabilityMeasure S] (Z : Γ→ℝ)
    (iz : Integrable Z S) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (hc : integralStage S Z 0=1) :
    (∫ z,|Z z-1| ∂S)=2*(integralStage S Z 1-1) := by
  have E : (fun z => |Z z-1|)=(fun z => 2*max (Z z) 1-Z z-1) := by
    funext z
    rcases le_total (Z z) 1 with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]; ring
  have H0 : (∫ z,Z z ∂S)=1 := by
    unfold integralStage at hc
    rw [←hc]
    apply integral_congr_ae
    filter_upwards [pz] with z h
    exact (max_eq_left h).symm
  have imax := integrable_stage_max S iz 1
  have i2 := imax.const_mul (2:ℝ)
  rw [E]
  change (∫ z, ((fun x => 2*max (Z x) 1)-Z) z-(fun _ : Γ => (1:ℝ)) z ∂S)=_
  rw [integral_sub (i2.sub iz) (integrable_const 1)]
  simp only [Pi.sub_apply]
  rw [integral_sub i2 iz,integral_const_mul,H0,integral_const]
  have i1 : S.real Set.univ=1 := by simp [measureReal_def]
  rw [i1,one_smul]
  unfold integralStage
  ring

#print axioms integral_three_exact_finite_with_high_stage

#print axioms integral_three_exact_finite_with_high_stage_ae
#print axioms integral_shoulder_highest_stage
#print axioms integral_shoulder_abs_deviation
end
end SharpIntervals
