import MathProofs.WassersteinDiskBoundarySurface
import MathProofs.WassersteinDiskKineticMinimum
import MathProofs.WassersteinKineticRepresentative

/-! Boundary data for the kinetic disk theorem can equivalently be
imposed on the actual surface, for all of its vertical approaches.
Null changes of the physical kernel preserve the result. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean 2
local notation "X" => (Fin 1 → ℝ)
local notation "Dsk" => (Metric.ball (0:E) 1)
local notation "B" => diskCollarBase
local notation "I" => (Ioc (0:ℝ) (1/4))
local notation "ℒ" => (volume : Measure E)
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Dsk)

def DiskFiberEndpoint (p : SingularDiskScalarPair) (κ : Kernel (Coord 2) (Coord 2))
    (k : Fin 2 × Bool) (x : X) (ξ : E) : Prop :=
  ∃ F : ℝ → Measure (Coord 2),
    (∀ t, IsProbabilityMeasure (F t)) ∧ (∀ t, F t unitTargetSquareᶜ = 0) ∧
    F =ᵐ[(volume : Measure ℝ).restrict I] (fun t ↦ κ ((T).symm (diskCollarInward k (x,t)))) ∧
    Tendsto (fun t ↦ wassersteinSquared (F t) (p.law false ξ)) (𝓝[I] 0) (𝓝 0)

def DiskSurfaceEndpoint (p : SingularDiskScalarPair) (κ : Kernel (Coord 2) (Coord 2)) : Prop :=
  ∀ᵐ ξ ∂diskBoundaryMeasure, ∀ k x, x ∈ B → diskPlaque k x = ξ → DiskFiberEndpoint p κ k x ξ

theorem diskCollarInward_zero_eq_plaque (k : Fin 2 × Bool) (x : X) :
    diskCollarInward k (x,0) = diskPlaque k x := by
  simp [diskCollarInward_apply,diskPlaque]

theorem diskKineticEndpoint_iff_surfaceEndpoint (p : SingularDiskScalarPair)
    (κ : Kernel (Coord 2) (Coord 2)) :
    DiskKineticEndpoint p κ ↔ DiskSurfaceEndpoint p κ := by
  have same : DiskKineticEndpoint p κ ↔
      ∀ k, ∀ᵐ x ∂(volume : Measure X).restrict B, DiskFiberEndpoint p κ k x (diskPlaque k x) := by
    unfold DiskKineticEndpoint DiskFiberEndpoint
    simp_rw [diskCollarInward_zero_eq_plaque]
  rw [same]
  refine ⟨?_,?_⟩
  · intro H
    unfold DiskSurfaceEndpoint
    rw [ae_iff]
    let S (k : Fin 2 × Bool) :=
      {x | ¬DiskFiberEndpoint p κ k x (diskPlaque k x)} ∩ B
    have hS (k : Fin 2 × Bool) : volume (S k) = 0 := by
      have h := H k
      simpa only [ae_iff,Measure.restrict_apply' diskCollarBase_measurable] using h
    have N : diskBoundaryMeasure (⋃ k, diskPlaque k '' S k) = 0 :=
      measure_iUnion_null (fun k ↦ (diskPlaque_surface_null_iff k inter_subset_right).2 (hS k))
    refine le_antisymm ((measure_mono ?_).trans_eq N) (zero_le _)
    intro ξ hx
    change ¬ (∀ k x, x ∈ B → diskPlaque k x = ξ → DiskFiberEndpoint p κ k x ξ) at hx
    push_neg at hx
    obtain ⟨k,x,xB,eq,nh⟩ := hx
    have bad : ¬DiskFiberEndpoint p κ k x (diskPlaque k x) := by rwa [eq]
    exact mem_iUnion.mpr ⟨k,x,⟨bad,xB⟩,eq⟩
  · intro H k
    filter_upwards [diskPlaque_ae_of_surface_ae k H,
      ae_restrict_mem (μ:=volume) diskCollarBase_measurable] with x h xB
    exact h k x xB rfl

theorem disk_source_ae_on_strip {P : Coord 2 → Prop}
    (ae : ∀ᵐ x ∂(volume : Measure (Coord 2)).restrict D, P x)
    (k : Fin 2 × Bool) {s : ℝ} (hs : s ≤ 1/4) :
    ∀ᵐ z ∂(Measure.prod (volume : Measure X) (volume : Measure ℝ)).restrict (B ×ˢ Ioc 0 s),
      P ((T).symm (diskCollarInward k z)) := by
  have mp : MeasurePreserving T (volume : Measure (Coord 2)) ℒ := PiLp.volume_preserving_toLp (Fin 2)
  have mf := (MeasurePreserving.symm (T).toHomeomorph.toMeasurableEquiv mp).comp
    (diskCollarInward_preserving k)
  have hD : MeasurableSet D := (Metric.isOpen_ball.preimage (T).continuous).measurableSet
  have α := mf.quasiMeasurePreserving.ae ((ae_restrict_iff' hD).mp ae)
  apply (ae_restrict_iff' (diskCollarBase_measurable.prod measurableSet_Ioc)).mpr
  filter_upwards [α] with z hz hz'
  apply hz
  change T ((T).symm (diskCollarInward k z)) ∈ Dsk
  rw [ContinuousLinearEquiv.apply_symm_apply,diskCollarInward_apply]
  exact diskCollarChart_inward k.1 k.2 hz'.1 ⟨hz'.2.1,hz'.2.2.trans hs⟩

theorem diskKineticEndpoint_congr_kernel_ae (p : SingularDiskScalarPair)
    {κ η : Kernel (Coord 2) (Coord 2)} (ae : κ =ᵐ[volume.restrict D] η) :
    DiskKineticEndpoint p κ ↔ DiskKineticEndpoint p η := by
  have Eq (k : Fin 2 × Bool) :
      ∀ᵐ x ∂(volume : Measure X).restrict B,
        ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          κ ((T).symm (diskCollarInward k (x,t))) = η ((T).symm (diskCollarInward k (x,t))) := by
    have u := disk_source_ae_on_strip (P:=fun x ↦ κ x = η x) ae k (le_rfl : (1:ℝ)/4 ≤ 1/4)
    rw [← Measure.prod_restrict] at u
    exact ae_ae_of_ae_prod u
  constructor
  · intro h k
    filter_upwards [h k,Eq k] with x ⟨F,fp,fs,fe,ft⟩ eq
    exact ⟨F,fp,fs,fe.trans eq,ft⟩
  · intro h k
    filter_upwards [h k,Eq k] with x ⟨F,fp,fs,fe,ft⟩ eq
    exact ⟨F,fp,fs,fe.trans (Filter.EventuallyEq.symm eq),ft⟩

theorem SingularDiskScalarPair.kinetic_ge_of_surfaceEndpoint_supported_ae
    (p : SingularDiskScalarPair) (κ : Kernel (Coord 2) (Coord 2)) [IsMarkovKernel κ]
    (sκ : ∀ᵐ x ∂(volume : Measure (Coord 2)).restrict D, κ x unitTargetSquareᶜ = 0)
    (tr : DiskSurfaceEndpoint p κ) (neg : Bool) :
    dirichletEnergy D (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)) ≤ dirichletEnergy D κ := by
  have zeroS : (0 : Coord 2) ∈ unitTargetSquare := by
    change (-1 : Coord 2) ≤ 0 ∧ (0 : Coord 2) ≤ 1
    constructor <;> intro i <;> norm_num
  obtain ⟨η,hη,eq,cs⟩ := kernel_supported_representative κ isClosed_Icc.measurableSet zeroS sκ
  letI := hη
  have tk := (diskKineticEndpoint_iff_surfaceEndpoint p κ).mpr tr
  have te := (diskKineticEndpoint_congr_kernel_ae p eq).mpr tk
  exact (p.kinetic_ge_of_endpoints η cs te neg).trans_eq (dirichletEnergy_congr_kernel_ae eq)

#print axioms diskKineticEndpoint_iff_surfaceEndpoint
#print axioms disk_source_ae_on_strip
#print axioms diskKineticEndpoint_congr_kernel_ae
#print axioms SingularDiskScalarPair.kinetic_ge_of_surfaceEndpoint_supported_ae
end
end WassersteinHarmonicMapUniqueness
