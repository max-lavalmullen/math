import MathProofs.OrderValueThreeExactIntegrable
import MathProofs.OrderValueFourPointPanel
import MathProofs.OrderValueRareShiftAENonneg
import MathProofs.OrderValueSpread

namespace OrderValue
open MeasureTheory
noncomputable section

/-- The cap of an offer at either of the other offers' means. -/
def crossCaps (F G J : ℝ → ℝ) : Fin 6 → ℝ :=
  ![F 0+G 0-F (G 0), G 0+F 0-G (F 0), J 0+F 0-J (F 0),
    F 0+J 0-F (J 0), G 0+J 0-G (J 0), J 0+G 0-J (G 0)]

private theorem nn {α : Type*} [MeasurableSpace α] (M : Measure α) (V : α → ℝ)
    (p : ∀ x, 0≤V x) (a : ℝ) : 0 ≤ integralStage M V a :=
  integral_nonneg (fun x => (p x).trans (le_max_left _ _))

private theorem sn {n : ℕ} (L : Law n) (a : ℝ) : 0 ≤ stop L a :=
  (mu_nonneg L).trans (stop_ge_mu L a)

/-- Compress the middle offer without changing its mean or either
three-offer value; the other two stages can be held fixed. -/
theorem integral_middle_four_point_with_both_knots {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ x, 0≤Y x)
    (F J : ℝ → ℝ) (f0 : ∀ x, 0≤F x) (j0 : ∀ x, 0≤J x) :
    ∃ X : Law 4,
      stop X 0=integralStage P Y 0 ∧
      stop X (J 0)=integralStage P Y (J 0) ∧
      stop X (F 0)=integralStage P Y (F 0) ∧
      hF F (stop X) J=hF F (integralStage P Y) J ∧
      rF F (stop X) J=rF F (integralStage P Y) J := by
  let t : Fin 5 → ℝ := ![J 0,F 0,pairF J F,pairF F J,avgF J F]
  have tn (i : Fin 5) : 0≤t i := by
    fin_cases i
    · exact j0 _
    · exact f0 _
    · exact j0 _
    · exact f0 _
    · exact div_nonneg (add_nonneg (j0 _) (f0 _)) (by norm_num)
  obtain ⟨X,e0,E⟩ := integral_stage_four_point_panel P Y hy iy py t tn
  have e1 : stop X (J 0)=integralStage P Y (J 0) := E 0
  have e2 : stop X (F 0)=integralStage P Y (F 0) := E 1
  have e3 : stop X (pairF J F)=integralStage P Y (pairF J F) := E 2
  have e4 : stop X (pairF F J)=integralStage P Y (pairF F J) := E 3
  have e5 : stop X (avgF J F)=integralStage P Y (avgF J F) := E 4
  refine ⟨X,e0,e1,e2,?_,?_⟩
  · unfold hF
    rw [e5]
    simp only [avgF,pairF,e0,e1,e2]
  · unfold rF
    rw [e3,e4]
    simp only [pairF,e0,e1,e2]

/-- The full pair of online values of any integrable independent
triple is attained by a finite triple with the same three means.
Each offer also preserves its caps at both other means. -/
theorem integral_three_exact_four_point_all_cross_caps
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ x, 0≤X x) (py : ∀ y, 0≤Y y) (pz : ∀ z, 0≤Z z) :
    ∃ A B C : Law 4,
      mu A=integralStage P X 0 ∧ mu B=integralStage Q Y 0 ∧ mu C=integralStage S Z 0 ∧
      crossCaps (stop A) (stop B) (stop C) =
        crossCaps (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      hF (stop A) (stop B) (stop C)=
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      rF (stop A) (stop B) (stop C)=
        rF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  let F := integralStage P X
  let G := integralStage Q Y
  let J := integralStage S Z
  obtain ⟨A,am,aj,ag,h1,r1⟩ := integral_middle_four_point_with_both_knots P X hx ix px G J (nn Q Y py) (nn S Z pz)
  obtain ⟨B,bm,bj,ba,h2,r2⟩ := integral_middle_four_point_with_both_knots Q Y hy iy py (stop A) J (sn A) (nn S Z pz)
  obtain ⟨C,cm,cb,ca,h3,r3⟩ := integral_middle_four_point_with_both_knots S Z hz iz pz (stop A) (stop B) (sn A) (sn B)
  refine ⟨A,B,C,?_,?_,?_,?_,?_,?_⟩
  · rwa [stop_zero_eq] at am
  · rwa [stop_zero_eq] at bm
  · rwa [stop_zero_eq] at cm
  · change crossCaps (stop A) (stop B) (stop C) = crossCaps F G J
    change stop A 0 = F 0 at am
    change stop B 0 = G 0 at bm
    change stop C 0 = J 0 at cm
    change stop A (J 0) = F (J 0) at aj
    change stop A (G 0) = F (G 0) at ag
    change stop B (J 0) = G (J 0) at bj
    change stop B (stop A 0) = G (stop A 0) at ba
    change stop C (stop B 0) = J (stop B 0) at cb
    change stop C (stop A 0) = J (stop A 0) at ca
    rw [am] at ba ca
    rw [bm] at cb
    unfold crossCaps
    rw [am,bm,cm,ag,ba,ca,aj,bj,cb]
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

/-- Almost-sure nonnegativity suffices on arbitrary probability spaces. -/
theorem integral_three_exact_four_point_all_cross_caps_ae
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z) :
    ∃ A B C : Law 4,
      mu A=integralStage P X 0 ∧ mu B=integralStage Q Y 0 ∧ mu C=integralStage S Z 0 ∧
      crossCaps (stop A) (stop B) (stop C) =
        crossCaps (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      hF (stop A) (stop B) (stop C)=
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      rF (stop A) (stop B) (stop C)=
        rF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  have h := integral_three_exact_four_point_all_cross_caps P Q S
    (fun x => max (X x) 0) (fun y => max (Y y) 0) (fun z => max (Z z) 0)
    (hx.max measurable_const) (hy.max measurable_const) (hz.max measurable_const)
    (integrable_stage_max P ix 0) (integrable_stage_max Q iy 0) (integrable_stage_max S iz 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
  rwa [integralStage_nonneg_version P X px,integralStage_nonneg_version Q Y py,
    integralStage_nonneg_version S Z pz] at h

#print axioms integral_middle_four_point_with_both_knots
#print axioms integral_three_exact_four_point_all_cross_caps_ae
#print axioms integral_three_exact_four_point_all_cross_caps
end
end OrderValue
