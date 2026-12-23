import MathProofs.WassersteinPhaseEuclideanWeak
import MathProofs.WassersteinDualIsotropy
import MathProofs.WassersteinTransportDualIncrement

/-! The directional scalar observable flux is the expectation of the
derivative paired with the actual projected Eulerian velocity. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1200000
variable {d q : ℕ}
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "T" => phaseCoordinatesToEuclidean d

def phaseDirectionalVelocity (e : E) (v : Fin d → P → Y) (p : P) : Y :=
  ∑ i : Fin d, (e i) • v i p

theorem phaseDirectionalVelocity_euclidean (e : E) (v : Fin d → P → Y) (p : P) :
    dualEuclidean q (phaseDirectionalVelocity e v p) =
      directionSum (fun i ↦ dualEuclidean q (v i p)) e := by
  change (phaseCoordinatesToEuclidean q) (phaseDirectionalVelocity e v p) = _
  rw [phaseDirectionalVelocity, directionSum, _root_.map_sum]
  simp_rw [map_smul]
  rfl

theorem phase_directional_velocity_memLp {U : Set X} {κ : Kernel X Y}
    {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (e : E) :
    MemLp (phaseDirectionalVelocity e v) 2 (phaseMeasure U κ) := by
  apply memLp_finset_sum
  intro i _
  have hi : MemLp (v i) 2 (phaseMeasure U κ) :=
    memLp_pi_iff.mpr (admissible_coordinate_memLp hv i)
  exact hi.const_smul (e i)

theorem phase_directional_action_integrable {U : Set X} {κ : Kernel X Y}
    {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (e : E) :
    Integrable (fun p ↦ ‖dualEuclidean q (phaseDirectionalVelocity e v p)‖^2)
      (phaseMeasure U κ) := by
  have h := phase_directional_velocity_memLp hv e
  have J (j : Fin q) : Integrable (fun p ↦ (phaseDirectionalVelocity e v p j)^2)
      (phaseMeasure U κ) := by
    have J0 := (memLp_pi_iff.mp h) j
    exact (memLp_two_iff_integrable_sq J0.aestronglyMeasurable).mp J0
  have eq (p : P) : ‖dualEuclidean q (phaseDirectionalVelocity e v p)‖^2 =
      ∑ j : Fin q, (phaseDirectionalVelocity e v p j)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change ‖phaseDirectionalVelocity e v p j‖^2 = _
    rw [Real.norm_eq_abs,sq_abs]
  simp_rw [eq]
  exact integrable_finset_sum _ (fun i _ ↦ J i)

theorem phase_directional_observable_flux {U : Set X}
    {κ : Kernel X Y} [IsMarkovKernel κ] (mU : MeasurableSet U) (hU : volume U < ⊤)
    {v : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (e : E)
    {f : Y → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    let G (x : E) := T (fun i ↦ U.indicator
      (fun p ↦ ∫ y, fderiv ℝ f y (v i (p,y)) ∂κ p) ((T).symm x))
    ∀ᵐ x ∂volume.restrict U, directionGrad G e (T x) =
      ∫ y, fderiv ℝ f y (phaseDirectionalVelocity e v (x,y)) ∂κ x := by
  letI := phaseFinite U κ hU
  let g (i : Fin d) (x : X) := ∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x
  have hi (i : Fin d) : ∀ᵐ x ∂volume.restrict U,
      Integrable (fun y ↦ fderiv ℝ f y (v i (x,y))) (κ x) := by
    have L := (phase_observable_flux_joint_memLp hU hv i hf hfc).integrable (by norm_num)
    exact ((Measure.integrable_compProd_iff L.aestronglyMeasurable).mp L).1
  dsimp only
  have aeU : ∀ᵐ x ∂volume.restrict U, x ∈ U := ae_restrict_mem mU
  filter_upwards [ae_all_iff.mpr hi,aeU] with x hxi hx
  have dg : directionGrad (fun a ↦ T (fun i ↦ U.indicator (g i) ((T).symm a))) e (T x) =
        ∑ i : Fin d, e i * g i x := by
    rw [directionGrad, real_inner_comm, PiLp.inner_apply]
    simp [phaseCoordinatesToEuclidean, RCLike.inner_apply, g, hx, mul_comm]
  change directionGrad (fun a ↦ T (fun i ↦ U.indicator (g i) ((T).symm a))) e (T x) = _
  rw [dg]
  have ex (y : Y) : fderiv ℝ f y (phaseDirectionalVelocity e v (x,y)) =
      ∑ i : Fin d, e i * fderiv ℝ f y (v i (x,y)) := by
    simp only [phaseDirectionalVelocity,_root_.map_sum,map_smul,smul_eq_mul]
  simp_rw [ex]
  rw [integral_finset_sum _ (fun i _ ↦ (hxi i).const_mul (e i))]
  simp_rw [integral_const_mul,g]

#print axioms phaseDirectionalVelocity_euclidean
#print axioms phase_directional_velocity_memLp
#print axioms phase_directional_action_integrable
#print axioms phase_directional_observable_flux
end
end WassersteinHarmonicMapUniqueness
