import MathProofs.WassersteinRadialMaximum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

/-- Affine orthogonal motions about an arbitrary fixed center preserve volume
and the radial averaging operator used to build the harmonic kernel. -/
def centeredOrthogonal (c : E) (A : E ≃ₗᵢ[ℝ] E) (x : E) : E :=
  c + A (x-c)

theorem centeredOrthogonal_isometry (c : E) (A : E ≃ₗᵢ[ℝ] E) :
    Isometry (centeredOrthogonal c A) := by
  apply Isometry.of_dist_eq
  intro x y
  unfold centeredOrthogonal
  rw [dist_add_left, A.isometry.dist_eq]
  simp only [dist_eq_norm]
  congr 1
  abel

theorem centeredOrthogonal_measurePreserving (c : E) (A : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (centeredOrthogonal c A) (volume : Measure E) volume := by
  simpa only [centeredOrthogonal, sub_eq_add_neg, Function.comp_def] using
    (measurePreserving_add_left volume c).comp
      (A.measurePreserving.comp (measurePreserving_add_right volume (-c)))

@[simp] theorem centeredOrthogonal_self (c : E) (A : E ≃ₗᵢ[ℝ] E) :
    centeredOrthogonal c A c = c := by simp [centeredOrthogonal]

theorem centeredOrthogonal_radialDensity (c : E) (A : E ≃ₗᵢ[ℝ] E) (x z : E) (r : ℝ) :
    normalizedRadialDensity (d := d) (centeredOrthogonal c A x) r (centeredOrthogonal c A z) =
      normalizedRadialDensity (d := d) x r z := by
  have D : ‖centeredOrthogonal c A z - centeredOrthogonal c A x‖ = ‖z-x‖ := by
    simpa only [dist_eq_norm] using (centeredOrthogonal_isometry c A).dist_eq z x
  unfold normalizedRadialDensity radialKernelScale harmonicRadialKernel
  simp only [norm_smul, D]

theorem centeredOrthogonal_radialAverage (c : E) (A : E ≃ₗᵢ[ℝ] E) (u : E → ℝ) (x : E) (r : ℝ) :
    normalizedRadialAverage (d := d) (u ∘ centeredOrthogonal c A) r x =
      normalizedRadialAverage (d := d) u r (centeredOrthogonal c A x) := by
  rw [normalizedRadialAverage, normalizedRadialAverage,
    ← (centeredOrthogonal_measurePreserving c A).integral_comp
      ((centeredOrthogonal_isometry c A).isClosedEmbedding.measurableEmbedding)
      (fun y ↦ normalizedRadialDensity (d := d) (centeredOrthogonal c A x) r y * u y)]
  simp only [Function.comp_apply, centeredOrthogonal_radialDensity]

theorem HasInteriorRadialMean.centeredOrthogonal_ball {c : E} {R : ℝ} {u : E → ℝ}
    (h : HasInteriorRadialMean (Metric.ball c R) u) (A : E ≃ₗᵢ[ℝ] E) :
    HasInteriorRadialMean (Metric.ball c R) (u ∘ centeredOrthogonal c A) := by
  intro x hx r r' hr hrr S
  let T := centeredOrthogonal c A
  have iso := centeredOrthogonal_isometry c A
  have dx (y : E) : dist (T y) c = dist y c := by
    simpa only [T,centeredOrthogonal_self] using iso.dist_eq y c
  have H (y : E) : y ∈ Metric.ball c R ↔ T y ∈ Metric.ball c R := by simp [Metric.mem_ball,dx]
  have surj : Function.Surjective T := by
    intro y
    refine ⟨centeredOrthogonal c A.symm y,?_⟩
    simp [T,centeredOrthogonal]
  have S' : Metric.closedBall (T x) r' ⊆ Metric.ball c R := by
    intro y hy
    obtain ⟨z,rfl⟩ := surj y
    exact (H z).mp (S (show z ∈ Metric.closedBall x r' by simpa only [Metric.mem_closedBall, T, iso.dist_eq] using hy))
  rw [centeredOrthogonal_radialAverage]
  exact h (T x) ((H x).mp hx) r r' hr hrr S'

#print axioms centeredOrthogonal_measurePreserving
#print axioms centeredOrthogonal_radialAverage
#print axioms HasInteriorRadialMean.centeredOrthogonal_ball
end
end WassersteinHarmonicMapUniqueness
