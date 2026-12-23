import MathProofs.WassersteinCanonicalPhysicalCapDual
import MathProofs.WassersteinNormalizedPatchBulk
import MathProofs.WassersteinCanonicalGreenMeasurable

/-! The physical smooth-cap estimate, with its bulk energy evaluated
from a simple supremum bound for the actual canonical Green function.
The coefficient is uniform in every higher derivative of the graph. -/
open Set Metric Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff NNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ℒX" => (volume : Measure X)

def canonicalSmoothCapBulkConstant (n : ℕ) (L : ℝ) : ℝ :=
  let C := canonicalPhysicalCapCutoffConstant n
  ((1+L^2)*(12*C))*((volume : Measure (SourceEuclidean n)).real
    (ball (0:SourceEuclidean n) 1)*4^n*C^2)

theorem canonicalSmoothCapBulkConstant_pos (n : ℕ) (L : ℝ) :
    0 < canonicalSmoothCapBulkConstant n L := by
  have C0 := canonicalPhysicalCapCutoffConstant_pos n
  have V0 : 0 < (volume : Measure (SourceEuclidean n)).real (ball (0:SourceEuclidean n) 1) := by
    exact ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' (measure_ball_lt_top.ne)
  unfold canonicalSmoothCapBulkConstant
  positivity

set_option maxHeartbeats 3300000 in
theorem canonical_smooth_physical_cap_dual_from_Green_sup
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L M : ℝ≥0} (gl : LipschitzWith L g) (lip : LipschitzWith M (fderiv ℝ g))
    (x₀ : X) {r : ℝ} (r0 : 0 < r)
    (shape : ∀ z ∈ ball (rellichGraphPoint i g x₀) (3*((L:ℝ)+2)*r),
      z ∈ Ω ↔ z ∈ rellichSmoothEpigraph i g)
    (separate : Disjoint (ball (rellichGraphPoint i g x₀) (3*((L:ℝ)+2)*r)) (closedBall (p:E) s))
    {t : ℝ} (t0 : 0 < t) (ht : 16*t ≤ r)
    {B : ℝ} (B0 : 0 ≤ B)
    (supG : ∀ x ∈ Ω ∩ closedBall (rellichGraphPoint i g x₀) (4*t),
      ‖canonicalGreenCandidate oΩ κ p x‖ ≤ B) :
    let A := canonicalSmoothCapBulkConstant (d+1) (L:ℝ)
    ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ closedBall (rellichGraphPoint i g x₀) t →
      (∫ z : frontier Ω, f z ∂κ p) ≤ (fundamentalFluxConstant (d+1))⁻¹ *
        (Real.sqrt (A*(B^2*((t⁻¹)^3*t^(d+1)))) *
          Real.sqrt (∫ x in closedBall x₀ (r/4), (f (rellichGraphPoint i g x))^2 ∂ℒX)) := by
  let y := rellichGraphPoint i g x₀
  let D := rellichSmoothEpigraph i g
  let u := canonicalGreenCandidate oΩ κ p
  let C := canonicalPhysicalCapCutoffConstant (d+1)
  have C0 := canonicalPhysicalCapCutoffConstant_pos (d+1)
  obtain ⟨ψ,ψs,ψc,ψU,der,dual⟩ := canonical_smooth_physical_cap_projected_dual oΩ bΩ ch R0 sub
    κ rep hd p s0 inside i gs gl lip x₀ r0 shape separate t0 ht
  dsimp only
  intro f fs fc hf
  have oD : IsOpen D := (isOpen_lt (gs.continuous.comp continuous_fst) continuous_snd).preimage
    (rellichVerticalSplit i).symm.continuous
  have U (x : E) (hx : x ∈ D ∩ closedBall y (4*t)) : ‖u x‖ ≤ B := by
    have p : 0 ≤ (L:ℝ) := L.coe_nonneg
    have b : 4*t < 3*((L:ℝ)+2)*r := by nlinarith only [mul_nonneg p r0.le,ht,t0,r0]
    exact supG x ⟨(shape x (closedBall_subset_ball b hx.2)).mpr hx.1,hx.2⟩
  obtain ⟨_,_,bu⟩ := normalized_weak_patch_bulk_integral hd oD.measurableSet
    (canonicalGreenCandidate_measurable oΩ κ p).aestronglyMeasurable ((contDiff_infty.mp ψs) 1)
    t0 B0 C0.le (L:=(L:ℝ)) (ψU.trans ball_subset_closedBall) U der
  have Df := dual f fs fc hf
  refine Df.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (fundamentalFluxConstant_pos hd).le))
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt bu) (Real.sqrt_nonneg _)

#print axioms canonical_smooth_physical_cap_dual_from_Green_sup
end
end WassersteinHarmonicMapUniqueness
