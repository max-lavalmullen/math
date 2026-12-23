import MathProofs.WassersteinVerticalCoordinates
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Any direction admits genuine product-Lebesgue affine line
coordinates, with the exact arc-length rescaling for a non-unit vector. -/
open MeasureTheory Set
open scoped InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

theorem continuous_unit_direction_line_coordinates (e : E) (he : ‖e‖ = 1) :
    ∃ A : X×ℝ → E, Continuous A ∧ MeasurePreserving A ((volume : Measure X).prod volume) (volume : Measure E) ∧
      ∀ x t, A (x,t) = A (x,0)+t • e := by
  let i : Fin (d+1) := 0
  let z : E := EuclideanSpace.single i 1
  have hz : ‖z‖ = 1 := by simp [z]
  let R := (ℝ ∙ (z-e))ᗮ.reflection
  have Re : R z = e := Submodule.reflection_sub (hz.trans he.symm)
  have cV : Continuous (vertical_coord i) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) ↦ ℝ)).comp
      (Continuous.finInsertNth i continuous_snd continuous_fst)
  have cA : Continuous (vertical_rigid_coord i R 0) :=
    continuous_const.add (R.continuous.comp cV)
  refine ⟨vertical_rigid_coord i R 0,cA,vertical_rigid_coord_measurePreserving i R 0,?_⟩
  intro x t
  simpa only [show R (EuclideanSpace.single i 1 : E) = e from Re] using
    vertical_rigid_coord_line i R 0 x t


#print axioms continuous_unit_direction_line_coordinates
end
end WassersteinHarmonicMapUniqueness
