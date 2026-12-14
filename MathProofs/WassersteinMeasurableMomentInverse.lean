import MathProofs.WassersteinCompactLawSpace
import MathProofs.WassersteinDenseFiniteMeasureTests

/-! Compactly supported probability laws form a compact space in the
weak topology. On a countable dense moment family their inverse
moment map is Borel, with a fixed law off the closed moment range. -/
open MeasureTheory Set Filter Topology
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1350000
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem borel_probability_of_dense_measurable_moments
    {Z : Type*} [MeasurableSpace Z] {D : Set C(K,ℝ)} (dc : D.Countable) (dd : Dense D)
    (b : D → Z → ℝ) (mb : ∀ r, Measurable (b r))
    (a₀ : ProbabilityMeasure K) :
    let Good (z : Z) := ∃ a : ProbabilityMeasure K, ∀ r : D,
      (∫ y,r.val y ∂(a : Measure K)) = b r z
    let a (z : Z) := by classical exact if hz : Good z then hz.choose else a₀
    @Measurable Z (ProbabilityMeasure K) _ (borel (ProbabilityMeasure K)) a := by
  classical
  letI : Countable D := dc.to_subtype
  letI : CompactSpace (ProbabilityMeasure K) := compactSpace_weak_probability
  let E (a : ProbabilityMeasure K) (r : D) := ∫ y,r.val y ∂(a : Measure K)
  let B (z : Z) (r : D) := b r z
  have ec : Continuous E := continuous_pi fun r ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact r.val)
  have ei : Function.Injective E := by
    intro a a' he
    apply Subtype.ext
    exact finite_measure_eq_of_dense_tests (a : Measure K) (a' : Measure K) D dd fun r hr ↦ congrFun he ⟨r,hr⟩
  have emb := ec.isClosedEmbedding ei
  let Good (z : Z) := ∃ a : ProbabilityMeasure K, ∀ r : D,
    (∫ y,r.val y ∂(a : Measure K)) = b r z
  let a (z : Z) := if hz : Good z then hz.choose else a₀
  have eq : {z | Good z} = B ⁻¹' range E := by
    ext z
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,funext hp⟩
    · rintro ⟨p,hp⟩
      exact ⟨p,congrFun hp⟩
  have mB : Measurable B := measurable_pi_lambda _ mb
  have mg : MeasurableSet {z | Good z} :=
    eq ▸ mB emb.isClosed_range.measurableSet
  have ma : Measurable (E ∘ a) := by
    have eq' : E ∘ a = {z | Good z}.piecewise B (fun _ ↦ E a₀) := by
      funext z
      by_cases hz : Good z
      · rw [Function.comp_apply,show a z = hz.choose from dif_pos hz,
          piecewise_eq_of_mem {z | Good z} B (fun _ ↦ E a₀) (show z ∈ {z | Good z} from hz)]
        exact funext hz.choose_spec
      · rw [Function.comp_apply,show a z = a₀ from dif_neg hz,
          piecewise_eq_of_notMem {z | Good z} B (fun _ ↦ E a₀) (show z ∉ {z | Good z} from hz)]
    rw [eq']
    exact mB.piecewise mg measurable_const
  change @Measurable Z (ProbabilityMeasure K) _ (borel (ProbabilityMeasure K)) a
  rw [emb.isEmbedding.isInducing.eq_induced,borel_comap]
  intro S hS
  rcases hS with ⟨R,hR,rfl⟩
  have e : (inferInstance : MeasurableSpace (D → ℝ)) = borel (D → ℝ) := BorelSpace.measurable_eq
  have hR' : MeasurableSet R := (congrArg (fun m ↦ @MeasurableSet (D → ℝ) m R) e.symm).mp hR
  exact ma hR'

#print axioms borel_probability_of_dense_measurable_moments
end
end WassersteinHarmonicMapUniqueness
