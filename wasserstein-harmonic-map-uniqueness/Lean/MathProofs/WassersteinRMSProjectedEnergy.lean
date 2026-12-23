import MathProofs.WassersteinKineticRMSProjection
import MathProofs.WassersteinMixtureAction

/-! The coordinate RMS projection does not increase the actual
kinetic energy. It also preserves limits along Wasserstein trace paths. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1500000

def rmsKineticGradient {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    (v : Fin d → Phase d q → Coord q) (i : Fin d) (j : Fin q) (x : Coord d) : ℝ :=
  (∫ y,y j*v i (x,y) j ∂κ x)/coordinateRMS (κ x) j

theorem kinetic_coordinateRMS_full_projected_energy {d q : ℕ} {Ω : Set (Coord d)}
    (hΩ : IsOpen Ω) (fin : volume Ω < ⊤)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (mv : ∀ i, Measurable (v i))
    {S : Set (Coord q)} (hS : IsCompact S) (cs : ∀ x, κ x Sᶜ = 0) :
    let G := rmsKineticGradient κ v
    (∀ i j, weakDirectionalDerivative volume Ω (Pi.single i 1)
      (fun x ↦ coordinateRMS (κ x) j) (G i j)) ∧
    (∀ i j, Integrable (fun x ↦ (G i j x)^2) (volume.restrict Ω)) ∧
    ENNReal.ofReal ((1/2:ℝ)*∑ i : Fin d, ∑ j : Fin q, ∫ x in Ω,(G i j x)^2) ≤ kineticAction Ω κ v := by
  intro G
  haveI := phaseFinite Ω κ fin
  have H (i : Fin d) (j : Fin q) := kinetic_coordinateRMS_weak_and_energy hΩ fin hv mv hS cs i j
  refine ⟨fun i j ↦ (H i j).1,fun i j ↦ (H i j).2.1,?_⟩
  have iv (i : Fin d) (j : Fin q) := admissible_coordinate_memLp hv i j
  have I (i : Fin d) (j : Fin q) : Integrable (fun p ↦ (v i p j)^2) (phaseMeasure Ω κ) :=
    (memLp_two_iff_integrable_sq (iv i j).aestronglyMeasurable).mp (iv i j)
  rw [action_eq_realKinetic I,realKinetic]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have F : (∫ p,(v i p j)^2 ∂phaseMeasure Ω κ) = ∫ x in Ω,∫ y,(v i (x,y) j)^2 ∂κ x :=
    Measure.integral_compProd (I i j)
  rw [F]
  exact (H i j).2.2

theorem coordinateRMS_preserves_trace_limit {ι : Type*} {F : Filter ι}
    {q : ℕ} {μ : ι → Measure (Coord q)} {ν : Measure (Coord q)}
    (hμ : ∀ n (j : Fin q), MemLp (fun y : Coord q ↦ y j) 2 (μ n))
    (hν : ∀ j : Fin q, MemLp (fun y : Coord q ↦ y j) 2 ν)
    (ht : Tendsto (fun n ↦ wassersteinSquared (μ n) ν) F (𝓝 0)) (j : Fin q) :
    Tendsto (fun n ↦ coordinateRMS (μ n) j) F (𝓝 (coordinateRMS ν j)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε ε0
  have E : 0 < ENNReal.ofReal (ε^2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos ε0)
  filter_upwards [ht.eventually (Iio_mem_nhds E)] with n hn
  have A := coordinateRMS_wassersteinSquared (μ n) ν (hμ n) hν
  let t := coordinateRMS (μ n) j-coordinateRMS ν j
  have B : ENNReal.ofReal (t^2) ≤ wassersteinSquared (μ n) ν :=
    (ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun i _ ↦ sq_nonneg
      (coordinateRMS (μ n) i-coordinateRMS ν i)) (Finset.mem_univ j))).trans A
  have C : t^2 < ε^2 := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos ε0)).mp (B.trans_lt hn)
  change |t| < ε
  by_contra! Q
  have E := mul_le_mul Q Q ε0.le (abs_nonneg t)
  rw [← sq, ← sq, sq_abs] at E
  exact (not_le_of_lt C) E

#print axioms kinetic_coordinateRMS_full_projected_energy
#print axioms coordinateRMS_preserves_trace_limit
end
end WassersteinHarmonicMapUniqueness
