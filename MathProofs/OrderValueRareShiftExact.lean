import MathProofs.OrderValueRareShiftGlobalIntegral
import MathProofs.OrderValueRareShiftCurve

namespace OrderValue
open MeasureTheory Set
noncomputable section

/-- The worst ratio over all admissible nonnegative integrable shoulders is
the minimum of one explicit rational curve on a fixed compact interval.
A two-point shoulder attains that minimum at every sufficiently small
strictly positive spike probability. -/
theorem rare_shifted_exact_integrable :
    ∃ ε : ℝ, 0<ε ∧ ∃ hε : ε≤1/100, ∀ {e : ℝ} (e0 : 0<e) (ee : e≤ε),
      ∃ q ∈ shiftInterval, IsMinOn (fun p => shiftCurve p e) shiftInterval q ∧
        (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Y : Ω → ℝ) (hy : Measurable Y) (iy : Integrable Y P)
          (pos : ∀ ω, 0≤Y ω) (b1 : integralStage P Y 0≤1)
          {a : ℝ} (a0 : 0≤a) (a1 : a≤1),
          let X := rare a e a0 e0 (by have S := ee.trans hε; linarith only [S])
          shiftCurve q e≤hF (stop X) (integralStage P Y) (fun t=>max 1 t) /
            rF (stop X) (integralStage P Y) (fun t=>max 1 t)) ∧
        (∃ (a : ℝ) (a0 : 0≤a), a≤1 ∧ ∃ (Y : Law 2), mu Y≤1 ∧
          let X := rare a e a0 e0 (by have S := ee.trans hε; linarith only [S])
          0<rF (stop X) (stop Y) (fun t=>max 1 t) ∧
          hF (stop X) (stop Y) (fun t=>max 1 t) / rF (stop X) (stop Y) (fun t=>max 1 t) =
            shiftCurve q e) := by
  obtain ⟨δ,dd,T⟩ := rare_shifted_global_integrable
  let ε := min δ (1/100)
  refine ⟨ε,lt_min dd (by norm_num),min_le_right _ _,?_⟩
  intro e e0 ee
  have small : e≤1/100 := ee.trans (min_le_right _ _)
  have ec : e≤1 := by linarith only [small]
  have hI : IsCompact shiftInterval := isCompact_Icc
  obtain ⟨q,mq,minq⟩ := hI.exists_isMinOn ⟨optQ,optQ_mem_shiftInterval⟩
    (shift_curve_continuousOn e0.le small)
  have minP := isMinOn_iff.mp minq
  have q0 : 0≤shiftCurve q e := div_nonneg (shift_curve_parts_pos mq e0.le small).1.le
    (shift_curve_parts_pos mq e0.le small).2.le
  have qu := (minP optQ optQ_mem_shiftInterval).trans (shift_curve_optQ_upper e0.le small)
  refine ⟨q,mq,minq,?_,shift_curve_attained mq e0 small⟩
  intro Ω m P prob Y hy iy pos b1 a a0 a1
  dsimp only
  have one := rare_revealed_one_le P Y iy a e a0 e0 ec
  have R : 0<rF (stop (rare a e a0 e0 ec)) (integralStage P Y) (fun t=>max 1 t) :=
    lt_of_lt_of_le zero_lt_one one
  apply (le_div_iff₀ R).mpr
  exact T P Y hy iy pos b1 a0 a1 e0 ec (ee.trans (min_le_left _ _)) q0 qu
    (fun p pl pu => minP p ⟨pl,pu⟩)

#print axioms rare_shifted_exact_integrable
end
end OrderValue
