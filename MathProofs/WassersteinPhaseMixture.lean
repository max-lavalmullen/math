import MathProofs.WassersteinKineticMinimum
import MathProofs.WassersteinMixtureVariance

/-! The original phase law is affine in the target kernel. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} (Ω : Set (Coord d))
variable (μ ν : Kernel (Coord d) (Coord q))

def halfKernel : Kernel (Coord d) (Coord q) :=
  ⟨fun x ↦ halfLaw (μ x), Measure.measurable_of_measurable_coe _ (fun s hs ↦ by
    simp only [halfLaw, Measure.smul_apply, smul_eq_mul]
    exact measurable_const.mul (μ.measurable_coe hs))⟩

@[simp] theorem halfKernel_apply (x : Coord d) : halfKernel μ x = halfLaw (μ x) := rfl

instance [IsMarkovKernel μ] : IsFiniteKernel (halfKernel μ) := by
  constructor
  exact ⟨1, ENNReal.one_lt_top, fun x ↦ by simp [halfLaw, Measure.smul_apply]⟩

def equalKernel : Kernel (Coord d) (Coord q) := halfKernel μ + halfKernel ν

@[simp] theorem equalKernel_apply (x : Coord d) : equalKernel μ ν x = equalMixture (μ x) (ν x) := rfl

instance [IsMarkovKernel μ] [IsMarkovKernel ν] : IsMarkovKernel (equalKernel μ ν) :=
  ⟨fun x ↦ by rw [equalKernel_apply]; infer_instance⟩

theorem phaseMeasure_halfKernel [IsMarkovKernel μ] :
    phaseMeasure Ω (halfKernel μ) = halfLaw (phaseMeasure Ω μ) := by
  ext s hs
  rw [phaseMeasure, Measure.compProd_apply hs, halfLaw, Measure.smul_apply, smul_eq_mul,
    phaseMeasure, Measure.compProd_apply hs]
  simp_rw [halfKernel_apply, halfLaw, Measure.smul_apply, smul_eq_mul]
  exact lintegral_const_mul _ (μ.measurable_kernel_prodMk_left hs)

theorem phaseMeasure_equalKernel [IsMarkovKernel μ] [IsMarkovKernel ν] :
    phaseMeasure Ω (equalKernel μ ν) = equalMixture (phaseMeasure Ω μ) (phaseMeasure Ω ν) := by
  change (volume.restrict Ω).compProd (halfKernel μ + halfKernel ν) = _
  rw [Measure.compProd_add_right]
  change phaseMeasure Ω (halfKernel μ) + phaseMeasure Ω (halfKernel ν) = _
  rw [phaseMeasure_halfKernel,phaseMeasure_halfKernel,equalMixture]

theorem phaseFinite [IsMarkovKernel μ] (hΩ : volume Ω < ⊤) :
    IsFiniteMeasure (phaseMeasure Ω μ) := by
  haveI : IsFiniteMeasure ((volume : Measure (Coord d)).restrict Ω) := ⟨by
    rwa [Measure.restrict_apply_univ]⟩
  exact ⟨by rw [phaseMeasure,Measure.compProd_apply_univ]; exact measure_lt_top _ _⟩

theorem ae_halfLaw {X : Type*} [MeasurableSpace X] (σ : Measure X) : ae (halfLaw σ) = ae σ := by
  simp [halfLaw, Measure.ae_smul_measure_eq]

#print axioms phaseMeasure_equalKernel
#print axioms ae_halfLaw
end
end WassersteinHarmonicMapUniqueness
