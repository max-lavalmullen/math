import MathProofs.WassersteinKineticEuclideanSource
import MathProofs.WassersteinKineticMinimum

/-! A finite minimum admits a jointly Borel representative in each column.
Its Euclidean-source directional field retains the exact manuscript action. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {Ω : Set (Coord d)} {μ : Kernel (Coord d) (Coord q)}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ρ" => phaseMeasure Ω μ
local notation "ℒ" => (volume : Measure X)
local notation "U" => Measure.restrict ℒ (euclidSourceDomain Ω)

theorem admissible_velocity_measurable_version {v : Fin d → Phase d q → Y}
    (hv : AdmissibleVelocity Ω μ v) :
    ∃ w : Fin d → Phase d q → Y,
      (∀ i, Measurable (w i)) ∧ AdmissibleVelocity Ω μ w ∧
        kineticAction Ω μ w = kineticAction Ω μ v := by
  let w (i : Fin d) := (hv.1 i).mk (v i)
  have mw (i : Fin d) : Measurable (w i) := (hv.1 i).stronglyMeasurable_mk.measurable
  have eq : ∀ᵐ p ∂ρ, ∀ i, w i p = v i p := by
    apply ae_all_iff.mpr
    exact fun i ↦ (hv.1 i).ae_eq_mk.symm
  have aeq : kineticAction Ω μ w = kineticAction Ω μ v := kineticAction_congr_fields eq
  refine ⟨w,mw,⟨fun i ↦ (mw i).aestronglyMeasurable, aeq.symm ▸ hv.2.1,?_⟩,aeq⟩
  intro i ψ hψ hc hs
  rw [← hv.2.2 i ψ hψ hc hs]
  apply integral_congr_ae
  filter_upwards [eq] with p hp
  rw [hp i]

def euclidVelocity (v : Fin d → Phase d q → Y) (p : X×Y) (i : Fin d) : H :=
  dualEuclidean q (v i (euclidPhaseMap p))

theorem euclidVelocity_measurable {v : Fin d → Phase d q → Y}
    (mv : ∀ i, Measurable (v i)) (i : Fin d) :
    Measurable (fun p : X×Y ↦ euclidVelocity v p i) :=
  (dualEuclidean q).measurable.comp ((mv i).comp euclidPhaseMap_measurable)

theorem euclidVelocity_action (hΩ : MeasurableSet Ω) [IsMarkovKernel μ] [IsFiniteMeasure U]
    {v : Fin d → Phase d q → Y} (hv : AdmissibleVelocity Ω μ v)
    (mv : ∀ i, Measurable (v i)) :
    let η := (U).compProd (euclidSourceKernel μ)
    Integrable (fun p ↦ ∑ i, ‖euclidVelocity v p i‖^2) η ∧
    kineticAction Ω μ v = ENNReal.ofReal ((∫ p, ∑ i, ‖euclidVelocity v p i‖^2 ∂η)/2) := by
  let η := (U).compProd (euclidSourceKernel μ)
  let F (p : Phase d q) := ∑ i : Fin d, ∑ j : Fin q, (v i p j)^2
  have nF (p : Phase d q) : 0 ≤ F p :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have mF : Measurable F :=
    Finset.measurable_fun_sum _ (fun i _ ↦ Finset.measurable_fun_sum _ (fun j _ ↦
      (((measurable_pi_apply j).comp (mv i)).pow_const 2)))
  have iF : Integrable F ρ :=
    integrable_finset_sum _ (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦
      (memLp_two_iff_integrable_sq
        ((measurable_pi_apply j).comp (mv i)).aestronglyMeasurable).mp
        (admissible_coordinate_memLp hv i j)))
  have eq (p : X×Y) : (∑ i, ‖euclidVelocity v p i‖^2) = F (euclidPhaseMap p) := by
    unfold F euclidVelocity
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl
  have M : η.map euclidPhaseMap = ρ := euclidPhaseMap_push hΩ
  have im : Integrable (F ∘ euclidPhaseMap) η := by
    exact (integrable_map_measure mF.aestronglyMeasurable euclidPhaseMap_measurable.aemeasurable).mp
      (M.symm ▸ iF)
  have int : (∫ p, F (euclidPhaseMap p) ∂η) = ∫ p, F p ∂ρ := by
    rw [← integral_map euclidPhaseMap_measurable.aemeasurable mF.aestronglyMeasurable,M]
  change Integrable _ η ∧ _ = ENNReal.ofReal ((∫ p, ∑ i, ‖euclidVelocity v p i‖^2 ∂η)/2)
  simp_rw [eq]
  refine ⟨im,?_⟩
  rw [int,kineticAction,← ofReal_integral_eq_lintegral_ofReal iF (ae_of_all _ nF),
    ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ)),div_eq_mul_inv, mul_comm]
  norm_num [div_eq_mul_inv]

#print axioms admissible_velocity_measurable_version
#print axioms euclidVelocity_measurable
#print axioms euclidVelocity_action
end
end WassersteinHarmonicMapUniqueness
