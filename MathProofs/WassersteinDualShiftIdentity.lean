import MathProofs.WassersteinNonlocalScaling
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.Thickening

/-! Discrete integration by parts in the source variable, with exact
moving-domain indicators and compact source support. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Z : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  {m : Measure X} [m.IsAddRightInvariant]

theorem source_shift_compact_inside {C Ω : Set X} (hC : IsCompact C) (hΩ : IsOpen Ω)
    (sub : C ⊆ Ω) :
    ∃ r > 0, ∀ x ∈ C, ∀ a : X, ‖a‖ ≤ r → x+a ∈ Ω ∧ x-a ∈ Ω := by
  obtain ⟨r,rp,inside⟩ := hC.exists_cthickening_subset_open hΩ sub
  refine ⟨r,rp,fun x hx a ha ↦ ?_⟩
  have hp : dist (x+a) x ≤ r := by rw [dist_eq_norm,add_sub_cancel_left]; exact ha
  have hm : dist (x-a) x ≤ r := by
    rw [dist_eq_norm,show x-a-x = -a by abel,norm_neg]; exact ha
  exact ⟨inside (Metric.mem_cthickening_of_dist_le (x+a) x r C hx hp),
    inside (Metric.mem_cthickening_of_dist_le (x-a) x r C hx hm)⟩

theorem moving_shift_indicator_eq {C Ω : Set X} {a : X}
    (sub : C ⊆ Ω) (pl : ∀ x ∈ C, x+a ∈ Ω)
    (F : X → X → ℝ) (supp : ∀ x ∉ C, ∀ y, F x y = 0) :
    (fun x ↦ (Ω ∩ (fun x : X ↦ x+a) ⁻¹' Ω).indicator (fun x ↦ F x (x+a)) x) =
      fun x ↦ F x (x+a) := by
  classical
  funext x
  by_cases h : x ∈ C
  · have hh : x ∈ Ω ∩ (fun x : X ↦ x+a) ⁻¹' Ω := ⟨sub h,pl x h⟩
    exact indicator_of_mem hh _
  · by_cases hh : x ∈ Ω ∩ (fun x : X ↦ x+a) ⁻¹' Ω
    · exact indicator_of_mem hh _
    · rw [indicator_of_notMem hh,supp x h]

theorem moving_shift_discrete_ibp {C Ω : Set X} {a : X}
    (hΩ : MeasurableSet Ω) (sub : C ⊆ Ω) (pl : ∀ x ∈ C, x+a ∈ Ω)

    (F : X → X → ℝ) (supp : ∀ x ∉ C, ∀ y, F x y = 0)
    (i1 : Integrable (fun x ↦ F x (x+a)) m) (i0 : Integrable (fun x ↦ F x x) m) :
    (∫ x in Ω ∩ (fun x : X ↦ x+a) ⁻¹' Ω, F x (x+a)-F x x ∂m) =
      ∫ x in Ω, F (x-a) x-F x x ∂m := by
  classical
  have dom : MeasurableSet (Ω ∩ (fun x : X ↦ x+a) ⁻¹' Ω) :=
    hΩ.inter ((continuous_id.add continuous_const).measurable hΩ)
  have eq1 := moving_shift_indicator_eq sub pl F supp
  have eq0 := moving_shift_indicator_eq (a:=a) sub pl (fun x _ ↦ F x x) (fun x hx _ ↦ supp x hx x)
  have fold (x : X) : F (x-a) x = (fun y ↦ F y (y+a)) (x + (-a)) := by
    simp [sub_eq_add_neg,add_assoc]
  have i2 : Integrable (fun x ↦ F (x-a) x) m := by
    have mp := measurePreserving_add_right m (-a)
    have j := (show Integrable (fun y ↦ F y (y+a)) (m.map (fun x ↦ x+(-a))) by rwa [mp.map_eq])
      |>.comp_measurable (continuous_id.add continuous_const).measurable
    exact j.congr (ae_of_all _ (fun x ↦ (fold x).symm))
  have e2 : Ω.indicator (fun x ↦ F (x-a) x) = (fun x ↦ F (x-a) x) := by
    funext x
    by_cases h : x ∈ Ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      have hx : x-a ∉ C := fun he ↦ h (by simpa only [sub_add_cancel] using pl (x-a) he)
      rw [supp _ hx]
  have e0 : Ω.indicator (fun x ↦ F x x) = (fun x ↦ F x x) := by
    funext x
    by_cases h : x ∈ Ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h,supp x (fun h' ↦ h (sub h'))]
  rw [integral_sub i1.restrict i0.restrict,integral_sub i2.restrict i0.restrict,
    ← integral_indicator dom,← integral_indicator dom,← integral_indicator hΩ,
    ← integral_indicator hΩ,eq1,eq0,e2,e0]
  congr 1
  simp_rw [fold]
  exact (integral_add_right_eq_self (fun y ↦ F y (y+a)) (-a)).symm

#print axioms source_shift_compact_inside
#print axioms moving_shift_discrete_ibp
end
end WassersteinHarmonicMapUniqueness
