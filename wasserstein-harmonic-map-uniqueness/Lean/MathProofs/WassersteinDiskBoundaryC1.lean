import MathProofs.WassersteinDiskAntipodalBoundary
import MathProofs.WassersteinVectorBoundaryC1

/-! Compact-support smoothing is valid for the actual finite-action
boundary functional. When the phase measure is compactly supported,
the cutoff can be removed and no support restriction on C¹ tests is needed. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000

local notation "E" => SourceEuclidean 2
local notation "C" => Coord 2
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Metric.ball (0:E) 1)
local notation "P" => Phase 2 2
local notation "S" => unitTargetSquare

private theorem disk_boundary_as_joint (κ : Kernel C C) (v : Fin 2 → P → C)
    (i : Fin 2) (A : P → ℝ) :
    diskBoundaryFunctional κ v i A = phaseBoundaryFunctional D κ v i A := by
  unfold diskBoundaryFunctional phaseBoundaryFunctional
  simp only [← map_add,Prod.mk_add_mk,add_zero,zero_add]

theorem disk_sameBoundaryFunctional_c1_of_phase_compact {κ η : Kernel C C}
    [IsMarkovKernel κ] [IsMarkovKernel η] {v w : Fin 2 → P → C}
    (hv : AdmissibleVelocity D κ v) (hw : AdmissibleVelocity D η w)
    (h : DiskSameBoundaryFunctional κ η v w) {K : Set P} (hk : IsCompact K)
    (hae : ∀ᵐ p ∂phaseMeasure D κ, p ∈ K) (hae' : ∀ᵐ p ∂phaseMeasure D η, p ∈ K)
    (i : Fin 2) {A : P → ℝ} (as : ContDiff ℝ 1 A) :
    diskBoundaryFunctional κ v i A = diskBoundaryFunctional η w i A := by
  have H : PhaseSameBoundaryFunctional D κ η v w := by
    intro j B bs bc
    simpa only [disk_boundary_as_joint] using h j B bs bc
  simpa only [disk_boundary_as_joint] using
    phase_sameBoundaryFunctional_c1_of_phase_compact disk_finite_volume hv hw H hk hae hae' i as

theorem disk_phase_compact_of_square_support {κ : Kernel C C} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂(volume.restrict D), κ x Sᶜ = 0) :
    IsCompact ((T ⁻¹' Metric.closedBall (0:E) 1) ×ˢ S) ∧
      ∀ᵐ p ∂phaseMeasure D κ, p ∈ (T ⁻¹' Metric.closedBall (0:E) 1) ×ˢ S := by
  let K := T ⁻¹' Metric.closedBall (0:E) 1
  have kC : IsCompact K := by
    rw [show K = (T).symm '' Metric.closedBall (0:E) 1 by
      ext x
      constructor
      · intro hx
        exact ⟨T x,hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T ((T).symm y) ∈ Metric.closedBall (0:E) 1
        simpa only [(T).apply_symm_apply] using hy]
    exact (isCompact_closedBall _ _).image (T).symm.continuous
  have mS : MeasurableSet S := isClosed_Icc.measurableSet
  have mD : MeasurableSet D := (Metric.isOpen_ball.preimage (T).continuous).measurableSet
  refine ⟨kC.prod isCompact_Icc,?_⟩
  apply Measure.ae_compProd_of_ae_ae (kC.measurableSet.prod mS)
  filter_upwards [ae_restrict_mem mD,hκ] with x hx hxs
  have ys : ∀ᵐ y ∂κ x, y ∈ S := (ae_iff).mpr hxs
  exact ys.mono (fun y hy ↦ ⟨Metric.ball_subset_closedBall hx,hy⟩)

theorem SingularDiskScalarPair.shared_boundaryFunctional_c1 (p : SingularDiskScalarPair)
    (i : Fin 2) {A : P → ℝ} (as : ContDiff ℝ 1 A) :
    diskBoundaryFunctional
      (antipodalKernel (p.coordAtom false) (p.coordAtom_measurable false))
      (atomVelocity (p.coordAtom false)) i A =
    diskBoundaryFunctional
      (antipodalKernel (p.coordAtom true) (p.coordAtom_measurable true))
      (atomVelocity (p.coordAtom true)) i A := by
  have L := disk_phase_compact_of_square_support
    (Eventually.of_forall (p.antipodal_supported false))
  have R := disk_phase_compact_of_square_support
    (Eventually.of_forall (p.antipodal_supported true))
  exact disk_sameBoundaryFunctional_c1_of_phase_compact (p.admissible_atom_velocity false).1
    (p.admissible_atom_velocity true).1 p.shared_boundaryFunctional L.1 L.2 R.2 i as

/-- Componentwise equality is equivalent to equality on all ambient C¹
vector tests, with the divergence and transport terms summed over source
coordinates. No compact support is imposed on the test. -/
theorem disk_sameBoundaryFunctional_iff_vector_c1 {κ η : Kernel C C}
    [IsMarkovKernel κ] [IsMarkovKernel η] {v w : Fin 2 → P → C}
    (hv : AdmissibleVelocity D κ v) (hw : AdmissibleVelocity D η w)
    (hκ : ∀ᵐ x ∂(volume.restrict D), κ x Sᶜ = 0)
    (hη : ∀ᵐ x ∂(volume.restrict D), η x Sᶜ = 0) :
    DiskSameBoundaryFunctional κ η v w ↔
      ∀ A : P → C, ContDiff ℝ 1 A →
        (∑ i, diskBoundaryFunctional κ v i (fun p ↦ A p i)) =
        ∑ i, diskBoundaryFunctional η w i (fun p ↦ A p i) := by
  have L := disk_phase_compact_of_square_support hκ
  have R := disk_phase_compact_of_square_support hη
  have H : DiskSameBoundaryFunctional κ η v w ↔ PhaseSameBoundaryFunctional D κ η v w := by
    unfold DiskSameBoundaryFunctional PhaseSameBoundaryFunctional
    simp only [disk_boundary_as_joint]
  rw [H]
  simpa only [phaseVectorBoundaryFunctional,disk_boundary_as_joint] using
    phase_sameBoundaryFunctional_iff_vector_c1_of_phase_compact hv hw
      disk_finite_volume L.1 L.2 R.2

theorem SingularDiskScalarPair.both_kinetic_minimize_same_c1_boundary (p : SingularDiskScalarPair)
    {κ : Kernel C C} [IsMarkovKernel κ] {v : Fin 2 → P → C}
    (hv : AdmissibleVelocity D κ v) (cs : ∀ᵐ x ∂(volume.restrict D), κ x Sᶜ = 0)
    (h : ∀ A : P → C, ContDiff ℝ 1 A →
      (∑ i, diskBoundaryFunctional κ v i (fun z ↦ A z i)) =
      ∑ i, diskBoundaryFunctional (antipodalKernel (p.coordAtom false) (p.coordAtom_measurable false))
        (atomVelocity (p.coordAtom false)) i (fun z ↦ A z i)) (n : Bool) :
    dirichletEnergy D (antipodalKernel (p.coordAtom n) (p.coordAtom_measurable n)) ≤ dirichletEnergy D κ := by
  apply p.both_kinetic_minimize_same_boundary hv cs _ n
  exact (disk_sameBoundaryFunctional_iff_vector_c1 hv (p.admissible_atom_velocity false).1
    cs (Eventually.of_forall (p.antipodal_supported false))).mpr h

#print axioms disk_sameBoundaryFunctional_c1_of_phase_compact
#print axioms disk_phase_compact_of_square_support
#print axioms SingularDiskScalarPair.shared_boundaryFunctional_c1
#print axioms disk_sameBoundaryFunctional_iff_vector_c1
#print axioms SingularDiskScalarPair.both_kinetic_minimize_same_c1_boundary
end
end WassersteinHarmonicMapUniqueness
