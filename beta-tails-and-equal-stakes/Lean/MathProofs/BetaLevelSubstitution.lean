import MathProofs.BetaBranchOdds
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact integral change of variables for both beta energy-level branches. -/
namespace BetaTails
open MeasureTheory Set

noncomputable section

theorem leftLevel_image {A : ℝ} (hA : 0 < A) :
    leftLevel A '' Ioo 0 1 = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h := leftLevel_strictMono hA (show (0 : ℝ) ∈ Ico 0 1 by norm_num) ⟨hu.1.le,hu.2⟩ hu.1
    simpa [leftLevel_zero] using h
  · intro hs
    exact (leftLevel_existsUnique hA hs).exists

theorem rightLevel_image {A : ℝ} (hA : 0 < A) :
    rightLevel A '' Ioo 0 A = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨v,hv,rfl⟩
    have h := rightLevel_strictMono hA (show (0 : ℝ) ∈ Ico 0 A from ⟨le_rfl,hA⟩)
      ⟨hv.1.le,hv.2⟩ hv.1
    simpa [rightLevel_zero] using h
  · intro hs
    exact (rightLevel_existsUnique hA hs).exists

theorem leftAtLevel_leftLevel {A u : ℝ} (hA : 0 < A) (hu : u ∈ Ioo (0 : ℝ) 1) :
    leftAtLevel A (leftLevel A u) = u := by
  have hpos : leftLevel A u ∈ Ioi (0 : ℝ) := by
    rw [← leftLevel_image hA]
    exact ⟨u,hu,rfl⟩
  have ⟨hw,hW⟩ := leftAtLevel_spec hA hpos
  exact (leftLevel_strictMono hA).injOn ⟨hw.1.le,hw.2⟩ ⟨hu.1.le,hu.2⟩ hW

theorem rightAtLevel_rightLevel {A v : ℝ} (hA : 0 < A) (hv : v ∈ Ioo (0 : ℝ) A) :
    rightAtLevel A (rightLevel A v) = v := by
  have hpos : rightLevel A v ∈ Ioi (0 : ℝ) := by
    rw [← rightLevel_image hA]
    exact ⟨v,hv,rfl⟩
  have ⟨hw,hW⟩ := rightAtLevel_spec hA hpos
  exact (rightLevel_strictMono hA).injOn ⟨hw.1.le,hw.2⟩ ⟨hv.1.le,hv.2⟩ hW

theorem left_level_integral_transform {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), g s) =
      ∫ u in Ioo (0 : ℝ) 1, ((A+1)*u/((1-u)*(A+u))) * g (leftLevel A u) := by
  rw [← leftLevel_image hA]
  have hm : MonotoneOn (leftLevel A) (Ioo 0 1) :=
    (leftLevel_strictMono hA).monotoneOn.mono (fun _ hu => ⟨hu.1.le,hu.2⟩)
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun _ hu => (hasDerivAt_leftLevel hA hu.1.le hu.2).hasDerivWithinAt) hm g

theorem right_level_integral_transform {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), g s) =
      ∫ v in Ioo (0 : ℝ) A, ((A+1)*v/((1+v)*(A-v))) * g (rightLevel A v) := by
  rw [← rightLevel_image hA]
  have hm : MonotoneOn (rightLevel A) (Ioo 0 A) :=
    (rightLevel_strictMono hA).monotoneOn.mono (fun _ hv => ⟨hv.1.le,hv.2⟩)
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun _ hv => (hasDerivAt_rightLevel hA hv.1.le hv.2).hasDerivWithinAt) hm g

theorem left_level_integrable_transform {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun u => ((A+1)*u/((1-u)*(A+u))) * g (leftLevel A u)) (Ioo 0 1) := by
  rw [← leftLevel_image hA]
  have hm : MonotoneOn (leftLevel A) (Ioo 0 1) :=
    (leftLevel_strictMono hA).monotoneOn.mono (fun _ hu => ⟨hu.1.le,hu.2⟩)
  exact integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun _ hu => (hasDerivAt_leftLevel hA hu.1.le hu.2).hasDerivWithinAt) hm g

theorem right_level_integrable_transform {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun v => ((A+1)*v/((1+v)*(A-v))) * g (rightLevel A v)) (Ioo 0 A) := by
  rw [← rightLevel_image hA]
  have hm : MonotoneOn (rightLevel A) (Ioo 0 A) :=
    (rightLevel_strictMono hA).monotoneOn.mono (fun _ hv => ⟨hv.1.le,hv.2⟩)
  exact integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun _ hv => (hasDerivAt_rightLevel hA hv.1.le hv.2).hasDerivWithinAt) hm g

#print axioms leftAtLevel_leftLevel
#print axioms rightAtLevel_rightLevel
#print axioms left_level_integral_transform
#print axioms right_level_integral_transform
#print axioms left_level_integrable_transform
#print axioms right_level_integrable_transform
end
end BetaTails
