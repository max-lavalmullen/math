import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Differentiate the compact test pairing of a jointly smooth density
without requiring a global derivative bound outside its time window. -/
open MeasureTheory MeasureTheory.Measure Metric Set Filter Function
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => (Fin q → ℝ)

theorem regularized_density_compact_test_hasDerivAt {r : ℝ × Y → ℝ} (rs : ContDiff ℝ 1 r)
    {f : Y → ℝ} (fs : Continuous f) (fc : HasCompactSupport f) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ z, f z * r (u,z) ∂volume)
      (∫ z, f z * fderiv ℝ r (t,z) (1,0) ∂volume) t := by
  let K := tsupport f
  let ν := (volume : Measure Y).restrict K
  let D (u : ℝ) (z : Y) := f z * fderiv ℝ r (u,z) (1,0)
  let g (u : ℝ) (z : Y) := f z * r (u,z)
  have hC : Continuous (fun p : ℝ × Y ↦ D p.1 p.2) := fs.comp continuous_snd |>.mul
    ((rs.continuous_fderiv le_rfl).clm_apply continuous_const)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (x:=t) (r:=(1:ℝ))).prod fc).exists_bound_of_continuousOn
    hC.continuousOn
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr fc.measure_lt_top.ne
  have cv (u : ℝ) : Continuous (g u) := fs.mul (rs.continuous.comp
    (continuous_const.prodMk continuous_id))
  have cv' (u : ℝ) : Continuous (D u) :=
    hC.comp (continuous_const.prodMk continuous_id)
  have hf0 (z : Y) (hz : z ∉ K) : f z = 0 := by
    by_contra h
    exact hz (subset_closure h)
  have restr (u : ℝ) : (∫ z, g u z ∂ν) = ∫ z, g u z ∂volume := by
    rw [show ν = volume.restrict K from rfl, ← integral_indicator fc.isClosed.measurableSet]
    apply integral_congr_ae
    refine ae_of_all _ fun z ↦ ?_
    change K.indicator (g u) z = g u z
    by_cases hz : z ∈ K
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      simp [g,hf0 z hz]
  have restr' (u : ℝ) : (∫ z, D u z ∂ν) = ∫ z, D u z ∂volume := by
    rw [show ν = volume.restrict K from rfl, ← integral_indicator fc.isClosed.measurableSet]
    apply integral_congr_ae
    refine ae_of_all _ fun z ↦ ?_
    change K.indicator (D u) z = D u z
    by_cases hz : z ∈ K
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      simp [D,hf0 z hz]
  have ig : Integrable (g t) ν :=
    ((cv t).integrable_of_hasCompactSupport (fc.mul_right)).mono_measure restrict_le_self
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=g) (F':=D)
    (x₀:=t) (ε:=1) (bound:=fun _ ↦ B) zero_lt_one
    (Eventually.of_forall fun u ↦ (cv u).aestronglyMeasurable) ig (cv' t).aestronglyMeasurable
    ((ae_restrict_mem fc.isClosed.measurableSet).mono fun z hz u hu ↦
      hB (u,z) ⟨ball_subset_closedBall hu,hz⟩) (integrable_const _)
    (ae_of_all _ fun z u _ ↦ by
      have hp : HasDerivAt (fun a : ℝ ↦ (a,z)) (1,0) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u z)
      exact (((rs.differentiable_one (x:=(u,z))).hasFDerivAt).comp_hasDerivAt u hp).const_mul (f z))
  have h := ht.2
  rw [restr' t] at h
  have ee : (fun u ↦ ∫ z, g u z ∂ν) = fun u ↦ ∫ z, g u z ∂volume := funext restr
  rwa [ee] at h

#print axioms regularized_density_compact_test_hasDerivAt
end
end WassersteinHarmonicMapUniqueness
