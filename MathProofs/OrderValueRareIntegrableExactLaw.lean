import MathProofs.OrderValueRareIntegrableMass
import MathProofs.OrderValueRareIntegrableExtremizer
import MathProofs.OrderValueRareShiftAENonneg

namespace OrderValue
open Set MeasureTheory Filter
noncomputable section

/-- Every optimal integrable law has exactly the stated two support
points and mixing probability, even with only almost-sure nonnegativity. -/
theorem rare_integrable_extremizer_exact_law :
    ∃ ε : ℝ, 0<ε ∧ ∀ {e : ℝ} (e0 : 0<e) (ee : e≤ε),
      ∃ q∈shiftInterval, shiftCritical q e=0 ∧
        IsMinOn (fun p => shiftCurve p e) shiftInterval q ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Y : Ω → ℝ) (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ᵐ x ∂P, 0≤Y x)
          (by1 : integralStage P Y 0≤1) {a : ℝ} (a0 : 0≤a) (a1 : a≤1)
          (ec : e≤1),
          let X := rare a e a0 e0 ec
          shiftCurve q e * rF (stop X) (integralStage P Y) (fun t=>max 1 t) =
            hF (stop X) (integralStage P Y) (fun t=>max 1 t) →
          a=shiftMean q e ∧
          (∀ᵐ x ∂P, Y x=a ∨ Y x=1+(a-e)/2) ∧
          (P {x | Y x=1+(a-e)/2}).toReal=q := by
  obtain ⟨δ,d0,T⟩ := rare_integrable_extremizer_unique
  refine ⟨min δ (1/100),lt_min d0 (by norm_num),?_⟩
  intro e e0 ee
  obtain ⟨q,mq,rt,mn,U⟩ := T e0 (ee.trans (min_le_left _ _))
  refine ⟨q,mq,rt,mn,?_⟩
  intro Ω m P pr Y hy iy py by1 a a0 a1 ec X eq
  let V := fun x => max (Y x) 0
  have E : V =ᵐ[P] Y := by filter_upwards [py] with x hx using max_eq_left hx
  have st : integralStage P V=integralStage P Y := integralStage_nonneg_version P Y py
  have B : integralStage P V 0≤1 := by rw [st]; exact by1
  have FF : shiftCurve q e*rF (stop X) (integralStage P V) (fun t=>max 1 t) =
      hF (stop X) (integralStage P V) (fun t=>max 1 t) := by rw [st]; exact eq
  obtain ⟨am,sup,mean⟩ := U P V (hy.max measurable_const) (iy.congr E.symm)
    (fun _ => le_max_right _ _) B a0 a1 ec FF
  have YE : (∫ x,Y x ∂P)=∫ x,V x ∂P := integral_congr_ae E.symm
  have sup' : ∀ᵐ x ∂P,Y x=a ∨ Y x=1+(a-e)/2 := by
    filter_upwards [sup,E] with x hxy ex
    rw [←ex]; exact hxy
  have sm : e≤1/100 := ee.trans (min_le_right _ _)
  have al := shift_mean_lt_one mq.1 mq.2 e0.le sm
  have ae := (shifted_balance_admissible mq.1 mq.2 e0.le sm).2.1
  rw [←am] at al ae
  have ab : a<1+(a-e)/2 := by linarith only [al,ae,e0]
  exact ⟨am,sup',integral_two_point_mass P Y hy ab sup' (YE.trans mean)⟩

#print axioms rare_integrable_extremizer_exact_law
end
end OrderValue
