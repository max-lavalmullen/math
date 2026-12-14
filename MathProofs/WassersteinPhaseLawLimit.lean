import MathProofs.WassersteinConfinedMetric
import MathProofs.WassersteinKineticMinimum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Weak convergence of compact target fibers implies convergence of
fixed joint bounded continuous phase-test integrals. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1700000
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (Coord d)}
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "L" => Measure.restrict (volume : Measure X) Ω

theorem bounded_phase_test_limit {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    [IsFiniteMeasure (L)] {F : X×Y → ℝ}
    (cF : Continuous F) {B : ℝ} (bF : ∀ p, ‖F p‖ ≤ B)
    (κs : I → Kernel X Y) (κ : Kernel X Y)
    (mk : ∀ i, IsMarkovKernel (κs i)) [IsMarkovKernel κ]
    (a : I → X → P) (b : X → P)
    (ea : ∀ i x, κs i x = confinedLaw (a i x))
    (eb : ∀ x, κ x = confinedLaw (b x))
    (hb : ∀ᵐ x ∂L, Tendsto (fun i ↦ a i x) l (𝓝 (b x))) :
    Tendsto (fun i ↦ ∫ p, F p ∂phaseMeasure Ω (κs i)) l
      (𝓝 (∫ p, F p ∂phaseMeasure Ω κ)) := by
  let T (μ : Kernel X Y) (x : X) := ∫ y, F (x,y) ∂μ x
  have eq (μ : Kernel X Y) [IsMarkovKernel μ] :
      (∫ p, F p ∂phaseMeasure Ω μ) = ∫ x, T μ x ∂L := by
    letI : IsFiniteMeasure (phaseMeasure Ω μ) := ⟨by
      rw [phaseMeasure,Measure.compProd_apply_univ]; exact measure_lt_top _ _⟩
    have iF : Integrable F (phaseMeasure Ω μ) :=
      Integrable.of_bound cF.measurable.aestronglyMeasurable B (ae_of_all _ bF)
    exact Measure.integral_compProd iF
  have eqi (i : I) := @eq (κs i) (mk i)
  simp_rw [eqi, eq κ]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : X ↦ B)
  · exact Eventually.of_forall (fun i ↦ by
      letI := mk i
      exact (cF.stronglyMeasurable.integral_kernel_prod_right' (κ:=κs i)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun i ↦ ae_of_all _ fun x ↦ by
      letI := mk i
      simpa only [T,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
        (norm_integral_le_of_norm_le_const (μ:=κs i x) (ae_of_all _ fun y ↦ bF (x,y))))
  · exact integrable_const _
  filter_upwards [hb] with x h
  let f : K →ᵇ ℝ :=
    ⟨⟨fun y ↦ F (x,y.val),cF.comp (continuous_const.prodMk continuous_subtype_val)⟩,
      ⟨2*B,fun y z ↦ by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [bF (x,y.val),bF (x,z.val)])⟩⟩
  have e (m : P) :
      (∫ y, F (x,y) ∂confinedLaw m) = ∫ y, f y ∂(m : Measure K) :=
    integral_map measurable_subtype_coe.aemeasurable
      (cF.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  change Tendsto (fun i ↦ ∫ y, F (x,y) ∂κs i x) l (𝓝 (∫ y, F (x,y) ∂κ x))
  simp_rw [ea,eb,e]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f

#print axioms bounded_phase_test_limit
end
end WassersteinHarmonicMapUniqueness
