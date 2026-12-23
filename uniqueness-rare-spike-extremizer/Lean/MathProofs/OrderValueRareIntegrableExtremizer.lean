import MathProofs.OrderValueRareFiniteExtremizer
import MathProofs.OrderValueRareIntegrableSupport
import MathProofs.OrderValueRareExactStageTransfer
import MathProofs.OrderValueRareFiniteSupportStages

namespace OrderValue
open Set MeasureTheory Filter
noncomputable section

/-- In the small-positive-spike family, every attaining integrable
shoulder has the same two support points and the same mean. -/
theorem rare_integrable_extremizer_unique :
    ∃ ε : ℝ, 0<ε ∧ ∀ {e : ℝ} (e0 : 0<e) (ee : e≤ε),
      ∃ q∈shiftInterval, shiftCritical q e=0 ∧
        IsMinOn (fun p => shiftCurve p e) shiftInterval q ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Y : Ω → ℝ) (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ x, 0≤Y x)
          (by1 : integralStage P Y 0≤1) {a : ℝ} (a0 : 0≤a) (a1 : a≤1)
          (ec : e≤1),
          let X := rare a e a0 e0 ec
          shiftCurve q e * rF (stop X) (integralStage P Y) (fun t=>max 1 t) =
            hF (stop X) (integralStage P Y) (fun t=>max 1 t) →
          a=shiftMean q e ∧
          (∀ᵐ x ∂P, Y x=a ∨ Y x=1+(a-e)/2) ∧
          (∫ x,Y x ∂P)=a+((1+(a-e)/2)-a)*q := by
  obtain ⟨δ,d0,T⟩ := rare_finite_extremizer_unique
  refine ⟨min δ (1/100),lt_min d0 (by norm_num),?_⟩
  intro e e0 ee
  obtain ⟨q,mq,rt,mn,U⟩ := T e0 (ee.trans (min_le_left _ _))
  refine ⟨q,mq,rt,mn,?_⟩
  intro Ω m P pr Y hy iy py by1 a a0 a1 ec X eq
  let b := 1+(a-e)/2
  let F := stop X
  let Z := fun t : ℝ=>max 1 t
  obtain ⟨n,S,s0,sa,sb,sm,sH,sR⟩ := integral_middle_exact_stage P Y hy iy py F Z a b
  have sb1 : mu S≤1 := by
    rw [←stop_zero_eq,s0]; exact by1
  have ff : shiftCurve q e*rF F (stop S) Z=hF F (stop S) Z := by rw [sH,sR]; exact eq
  obtain ⟨am,sup,mass⟩ := U S sb1 a0 a1 ec ff
  have smol : e≤1/100 := ee.trans (min_le_right _ _)
  have al := shift_mean_lt_one mq.1 mq.2 e0.le smol
  have ae := (shifted_balance_admissible mq.1 mq.2 e0.le smol).2.1
  have h : a<b := by
    change a<1+(a-e)/2
    rw [←am] at al ae
    linarith only [al,ae,e0]
  obtain ⟨A,B,C⟩ := finite_two_point_stages S h sup
  have G0 : integralStage P Y 0=(∫ x,Y x ∂P) := by
    unfold integralStage
    simp_rw [max_eq_left (py _)]
  refine ⟨am,?_,?_⟩
  · apply integral_stage_two_point_support P Y iy h
    · rwa [sa,←stop_zero_eq,s0,G0] at A
    · rwa [sb] at B
    · rwa [sa,sb,sm] at C
  · rw [←G0,←s0,stop_zero_eq]
    exact finite_two_point_mean S h sup mass

#print axioms rare_integrable_extremizer_unique
end
end OrderValue
