import MathProofs.WassersteinDirectionalChordAction
import MathProofs.WassersteinMeasurableKineticField

/-! The trace of the original kinetic tensor dominates the action in
every direction at once, on one full-measure set of source points. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1550000
variable {d q : ℕ}
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q
local notation "T" => phaseCoordinatesToEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem directionSum_sq_le_trace (G : Fin d → EuclideanSpace ℝ (Fin q)) (z : E) :
    ‖directionSum G z‖^2 ≤ ‖z‖^2*∑ i, ‖G i‖^2 := by
  have n := norm_sum_le (s:=Finset.univ) (fun i : Fin d ↦ z i • G i)
  simp only [norm_smul,Real.norm_eq_abs] at n
  have u := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d ↦ |z i|) (fun i ↦ ‖G i‖)
  have eq : ‖z‖^2 = ∑ i : Fin d, |z i|^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs]
  rw [eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) n 2).trans u

def chordTrace (κ : Kernel X Y) (v : Fin d → P → Y) (x : E) : ℝ :=
  ∫ y, ∑ i, ‖euclidVelocity v (x,y) i‖^2 ∂euclidSourceKernel κ x

theorem chordTrace_measurable (κ : Kernel X Y) [IsMarkovKernel κ] {v : Fin d → P → Y}
    (mv : ∀ i, Measurable (v i)) : Measurable (chordTrace κ v) := by
  letI : IsMarkovKernel (euclidSourceKernel κ) := inferInstanceAs
    (IsMarkovKernel (κ.comap (EuclideanSpace.measurableEquiv (Fin d))
      (EuclideanSpace.measurableEquiv (Fin d)).measurable))
  have m : Measurable (fun p : E×Y ↦ ∑ i, ‖euclidVelocity v p i‖^2) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ (euclidVelocity_measurable mv i).norm.pow_const 2)
  exact (m.stronglyMeasurable.integral_kernel_prod_right' (κ:=euclidSourceKernel κ)).measurable

theorem chord_trace_action_ae {Ω : Set X} (mΩ : MeasurableSet Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin d → P → Y}
    [IsFiniteMeasure ((ℒ).restrict (euclidSourceDomain Ω))]
    (hv : AdmissibleVelocity Ω κ v) (mv : ∀ i, Measurable (v i)) :
    Integrable (chordTrace κ v) ((ℒ).restrict (euclidSourceDomain Ω)) ∧
    (∀ᵐ x ∂((ℒ).restrict (euclidSourceDomain Ω)), ∀ z : E,
      chordAction κ v x z ≤ ‖z‖^2*chordTrace κ v x) := by
  letI : IsMarkovKernel (euclidSourceKernel κ) := inferInstanceAs
    (IsMarkovKernel (κ.comap (EuclideanSpace.measurableEquiv (Fin d))
      (EuclideanSpace.measurableEquiv (Fin d)).measurable))
  obtain ⟨I,_⟩ := euclidVelocity_action mΩ hv mv
  obtain ⟨fib, IT⟩ := (Measure.integrable_compProd_iff I.aestronglyMeasurable).mp I
  have tr : ∀ x y, 0 ≤ ∑ i, ‖euclidVelocity v (x,y) i‖^2 :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by simpa only [chordTrace, Real.norm_of_nonneg (tr _ _)] using IT,?_⟩
  filter_upwards [fib] with x ix z
  let θ := euclidSourceKernel κ x
  let D (y : Y) := ‖directionSum (euclidVelocity v (x,y)) z‖^2
  let G (y : Y) := ‖z‖^2*∑ i, ‖euclidVelocity v (x,y) i‖^2
  have e : chordAction κ v x z = ∫ y, D y ∂θ := by
    simp only [chordAction,phaseDirectionalVelocity_euclidean]
    rfl
  have mD : Measurable D := by
    unfold D directionSum
    exact ((Finset.measurable_fun_sum _ (fun i _ ↦ measurable_const.smul
      ((euclidVelocity_measurable mv i).comp (measurable_const.prodMk measurable_id)))).norm).pow_const 2
  have iG : Integrable G θ := (show Integrable _ θ from ix).const_mul _
  have bd (y : Y) : D y ≤ G y := directionSum_sq_le_trace (euclidVelocity v (x,y)) z
  have iD := iG.mono' mD.aestronglyMeasurable (ae_of_all _ fun y ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (bd y))
  rw [e,chordTrace,← integral_const_mul]
  exact integral_mono iD iG bd

#print axioms directionSum_sq_le_trace
#print axioms chordTrace_measurable
#print axioms chord_trace_action_ae
end
end WassersteinHarmonicMapUniqueness
