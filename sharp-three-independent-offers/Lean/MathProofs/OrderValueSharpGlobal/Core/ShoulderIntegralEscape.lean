import MathProofs.OrderValueSharpGlobal.Core.ShoulderEscape
import MathProofs.OrderValueObservableTransfer
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

/-- Exact cap data transfer the smallest-offer escape bound to arbitrary
integrable laws. -/
theorem integral_shoulder_lowest_truncated
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (root : FlexibleCoverBox unit) :
    let F:=integralStage P X
    let G:=integralStage Q Y
    let J:=integralStage S Z
    let delta:=-(12*(rF F G J-hF F G J)-exactK*(3*hF F G J))
    F 0≤G 0 → G 0≤J 0 → J 0=1 → F 0+1-F 1≤(2:ℝ)^40*delta := by
  dsimp only
  intro hab hbc hc
  have H := integral_observable_transfer P Q S X Y Z hx hy hz ix iy iz px py pz
    (fun a b c v H R => a≤b → b≤c → c=1 →
      v 3≤(2:ℝ)^40*(-(12*(R-H)-exactK*(3*H))))
    (fun A B C ab bc c1 => by
      have E : crossCaps (stop A) (stop B) (stop C) 3=cap A 1 := by
        simp [crossCaps,stop_zero_eq,cap,c1]
      rw [E]
      exact shoulder_lowest_truncated A B C ab bc c1 root)
  dsimp only at H
  have G := H hab hbc hc
  simpa only [crossCaps,Matrix.cons_val_three,Matrix.cons_val_zero,hc] using G

theorem integral_truncation_identity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ)
    (ix : Integrable X P) (px : ∀ᵐ x ∂P, 0≤X x) :
    (∫ x,min (X x) 1 ∂P)=integralStage P X 0+1-integralStage P X 1 := by
  have E : (fun x => min (X x) 1)=(fun x => X x+1-max (X x) 1) := by
    funext x
    linarith only [min_add_max (X x) (1:ℝ)]
  have H0 : integralStage P X 0=(∫ x,X x ∂P) := by
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [px] with x h
    exact max_eq_left h
  have imax := integrable_stage_max P ix 1
  rw [E]
  change (∫ x,(X+fun _ : Ω => (1:ℝ)) x-max (X x) 1 ∂P)=_
  rw [integral_sub (ix.add (integrable_const 1)) imax]
  simp only [Pi.add_apply]
  rw [integral_add ix (integrable_const 1),integral_const,←H0]
  have i1 : P.real Set.univ=1 := by simp [measureReal_def]
  rw [i1,one_smul]
  rfl

#print axioms integral_shoulder_lowest_truncated
#print axioms integral_truncation_identity
end
end SharpIntervals
