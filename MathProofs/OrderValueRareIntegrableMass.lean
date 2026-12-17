import MathProofs.OrderValueRareIntegrableSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OrderValue
open MeasureTheory Filter Set
noncomputable section

/-- For an almost surely two-point offer, its mean uniquely fixes
the probability of the upper support point. -/
theorem integral_two_point_mass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hy : Measurable Y) {a b q : ℝ} (h : a<b)
    (sup : ∀ᵐ x ∂P,Y x=a ∨ Y x=b)
    (mean : (∫ x,Y x ∂P)=a+(b-a)*q) :
    (P {x | Y x=b}).toReal=q := by
  let S := {x | Y x=b}
  have hm : MeasurableSet S := measurableSet_eq_fun hy measurable_const
  let g := S.indicator (fun _ : Ω => b-a)
  have ig : Integrable g P := (integrable_const _).indicator hm
  have E : Y =ᵐ[P] (fun x => a+g x) := by
    filter_upwards [sup] with x hx
    rcases hx with l|u
    · have j : x∉S := fun hh => h.ne (l.symm.trans hh)
      simp [g,indicator_of_notMem j,l]
    · have j : x∈S := u
      simp [g,indicator_of_mem j,u]
  have A : (∫ x,Y x ∂P)=a+(P S).toReal*(b-a) := by
    rw [integral_congr_ae E]
    change (∫ x, (fun _ : Ω => a) x+g x ∂P)=_
    rw [integral_add (integrable_const a) ig]
    unfold g
    rw [integral_indicator_const _ hm]
    simp [Measure.real,smul_eq_mul]
  have d := sub_pos.mpr h
  apply mul_right_cancel₀ d.ne'
  linarith only [A,mean, mul_comm (b-a) q]

#print axioms integral_two_point_mass
end
end OrderValue
