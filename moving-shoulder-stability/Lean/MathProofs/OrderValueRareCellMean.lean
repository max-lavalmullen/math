import MathProofs.OrderValueLimit

namespace OrderValue
open MeasureTheory Filter Set
noncomputable section

/-- Compressing a cell to its conditional mean preserves every capped
expectation whose threshold does not cut the cell. Zero-mass cells
are included, with conditional mean defined to be zero. -/
theorem cell_mean_preserves_stop {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (iy : Integrable Y P) (s : Set Ω) (hs : MeasurableSet s) (t : ℝ)
    (side : (∀ x∈s, t≤Y x) ∨ (∀ x∈s, Y x≤t)) :
    let w := (P s).toReal
    let z := (∫ x in s,Y x ∂P)/w
    w*max z t = ∫ x in s,max (Y x) t ∂P := by
  let w := (P s).toReal
  let m := ∫ x in s,Y x ∂P
  let z := m/w
  have wf : P s≠⊤ := measure_ne_top P s
  change w*max z t = _
  by_cases w0 : w=0
  · have hn : P s=0 := ((ENNReal.toReal_eq_zero_iff (P s)).mp w0).resolve_right wf
    rw [w0,zero_mul,Measure.restrict_eq_zero.mpr hn]
    simp
  have wp : 0<w := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm w0)
  have iz : w*z=m := by dsimp [z]; field_simp [w0]
  have cons : (∫ _ : Ω in s,t ∂P)=w*t := by
    simp [w,Measure.real]
  have ys : Integrable Y (P.restrict s) := iy.integrableOn
  rcases side with left|right
  · have ae : ∀ᵐ x ∂P.restrict s,t≤Y x :=
      (ae_restrict_iff' hs).mpr (Eventually.of_forall left)
    have lt := integral_mono_ae (integrable_const t) ys ae
    change (∫ _ : Ω in s,t ∂P)≤m at lt
    rw [cons,←iz] at lt
    have zt := (mul_le_mul_left wp).mp lt
    rw [max_eq_left zt,iz]
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    exact (max_eq_left hx).symm
  · have ae : ∀ᵐ x ∂P.restrict s,Y x≤t :=
      (ae_restrict_iff' hs).mpr (Eventually.of_forall right)
    have lt := integral_mono_ae ys (integrable_const t) ae
    change m≤(∫ _ : Ω in s,t ∂P) at lt
    rw [cons,←iz] at lt
    have zt := (mul_le_mul_left wp).mp lt
    rw [max_eq_right zt,←cons]
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    exact (max_eq_right hx).symm

#print axioms cell_mean_preserves_stop
end
end OrderValue
