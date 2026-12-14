import MathProofs.WassersteinUnitBallIsotropy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-! The genuine orthogonal affine charts underlying the abstract
vertical trace estimates preserve the product Lebesgue measure. -/
open MeasureTheory MeasureTheory.Measure Set
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

def vertical_coord (i : Fin (d+1)) (z : X × ℝ) : E :=
  WithLp.toLp 2 (i.insertNth z.2 z.1)

theorem vertical_coord_measurePreserving (i : Fin (d+1)) :
    MeasurePreserving (vertical_coord i) ((volume : Measure X).prod volume) (volume : Measure E) := by
  have L : MeasurePreserving (@WithLp.toLp 2 (Fin (d+1) → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin (d+1))
  exact L.comp
    (((volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) ↦ ℝ) i).symm).comp measurePreserving_swap)

theorem vertical_coord_line (i : Fin (d+1)) (x : X) (t : ℝ) :
    vertical_coord i (x,t) = vertical_coord i (x,0) + t • (EuclideanSpace.single i 1 : E) := by
  ext j
  change Fin.insertNth (α := fun _ ↦ ℝ) i t x j = Fin.insertNth (α := fun _ ↦ ℝ) i 0 x j + t * (EuclideanSpace.single i 1 : E) j
  by_cases h : j = i
  · subst j
    simp
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

def vertical_rigid_coord (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E) (z : X × ℝ) : E :=
  c + R (vertical_coord i z)

theorem vertical_rigid_coord_measurePreserving (i : Fin (d+1))
    (R : E ≃ₗᵢ[ℝ] E) (c : E) :
    MeasurePreserving (vertical_rigid_coord i R c) ((volume : Measure X).prod volume) (volume : Measure E) :=
  (measurePreserving_add_left (volume : Measure E) c).comp
    (R.measurePreserving.comp (vertical_coord_measurePreserving i))

theorem vertical_rigid_coord_line (i : Fin (d+1))
    (R : E ≃ₗᵢ[ℝ] E) (c : E) (x : X) (t : ℝ) :
    vertical_rigid_coord i R c (x,t) = vertical_rigid_coord i R c (x,0) +
      t • R (EuclideanSpace.single i 1) := by
  unfold vertical_rigid_coord
  rw [vertical_coord_line,map_add,map_smul,add_assoc]

#print axioms vertical_rigid_coord_measurePreserving
#print axioms vertical_rigid_coord_line
end
end WassersteinHarmonicMapUniqueness
