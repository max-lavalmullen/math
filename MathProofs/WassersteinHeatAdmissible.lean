import MathProofs.WassersteinLatentHeatWeak
import MathProofs.WassersteinLatentHeatKernel
import MathProofs.WassersteinWeakFieldPush
import MathProofs.WassersteinKineticMinimum
import MathProofs.WassersteinHeatNoiseMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Actual admissible ambient continuity flux after variable Gaussian
smoothing: the latent velocity is projected in L² to the heated phase law. -/
open MeasureTheory ProbabilityTheory ContinuousLinearMap Set Filter
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ}
def latentHeatVelocity (b : Coord d → ℝ) (v : Fin d → Phase d q → Coord q)
    (i : Fin d) (p : Phase d q × Coord q) : Coord q :=
  v i p.1+(fderiv ℝ b p.1.1 (Pi.single i 1)) • p.2

theorem latentHeatVelocity_coordinate_memLp {Ω : Set (Coord d)} {κ : Kernel (Coord d) (Coord q)}
    [IsFiniteMeasure (phaseMeasure Ω κ)] {ν : Measure (Coord q)} [IsProbabilityMeasure ν]
    (hν : ∀ j : Fin q, MemLp (fun n ↦ n j) 2 ν)
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {b : Coord d → ℝ} (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b)
    (i : Fin d) (j : Fin q) :
    MemLp (fun p ↦ latentHeatVelocity b v i p j) 2 ((phaseMeasure Ω κ).prod ν) := by
  let ρ := phaseMeasure Ω κ
  let e : Coord d := Pi.single i 1
  let a (p : Phase d q × Coord q) := fderiv ℝ b p.1.1 e
  have c := ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hb.continuous_fderiv le_rfl))
  obtain ⟨C,hC⟩ := (hc.fderiv_apply ℝ e).exists_bound_of_continuous c
  have ca : Continuous a := c.comp (continuous_fst.comp continuous_fst)
  have hf : MemLp (fun p : Phase d q × Coord q ↦ a p*p.2 j) 2 (ρ.prod ν) :=
    ((hν j).comp_snd ρ).of_le_mul
      (ca.mul ((continuous_apply j).comp continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC p.1.1) (norm_nonneg _))
  have h0 := (admissible_coordinate_memLp hv i j).comp_fst ν
  exact h0.add hf

theorem variable_heat_ambient_admissible {Ω : Set (Coord d)}
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {ν : Measure (Coord q)} [IsProbabilityMeasure ν]
    (hν : ∀ j : Fin q, MemLp (fun n ↦ n j) 2 ν)
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ∃ w : Fin d → Phase d q → Coord q,
      AdmissibleVelocity Ω (latentHeatKernel b κ ν) w ∧
      kineticAction Ω (latentHeatKernel b κ ν) w ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin q,
          ∫ p, (latentHeatVelocity b v i p j)^2 ∂(phaseMeasure Ω κ).prod ν)) := by
  let ρ := phaseMeasure Ω κ
  let η := latentHeatKernel b κ ν
  let ξ := phaseMeasure Ω η
  let S := latentPhaseMap (q := q) b
  have hS : MeasurePreserving S (ρ.prod ν) ξ :=
    ⟨latentPhaseMap_measurable hb.continuous.measurable,
      (latentHeatKernel_phase_map hb.continuous.measurable κ ν Ω).symm⟩
  haveI : IsFiniteMeasure ξ := by
    rw [← hS.map_eq]; infer_instance
  have hW (i : Fin d) (j : Fin q) : MemLp (fun p ↦ latentHeatVelocity b v i p j) 2 (ρ.prod ν) :=
    latentHeatVelocity_coordinate_memLp hν hv (hb.of_le (by simp)) hc i j
  let u (i : Fin d) (j : Fin q) : Lp ℝ 2 (ρ.prod ν) :=
    (hW i j).toLp (fun p ↦ latentHeatVelocity b v i p j)
  let W : HilbertField ξ := WithLp.toLp 2 (fun p : Fin d × Fin q ↦
    velocityPushforward hS (u p.1 p.2))
  refine ⟨fieldRepresentative ξ W, ⟨fieldRepresentative_measurable ξ W, ?_, ?_⟩, ?_⟩
  · rw [kineticAction_fieldRepresentative]; exact ENNReal.ofReal_lt_top
  · intro i ψ hψ hComp hDom
    have hnI : Integrable (fun n : Coord q ↦ n) ν :=
      integrable_pi_iff.mpr (fun j ↦ (hν j).integrable (by norm_num))
    have hVI : Integrable (v i) ρ :=
      integrable_pi_iff.mpr (fun j ↦ (admissible_coordinate_memLp hv i j).integrable (by norm_num))
    let e : Coord d := Pi.single i 1
    have test (χ : Phase d q → ℝ) (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
        (ho : tsupport χ ⊆ Ω ×ˢ univ) :
        (∫ z, fderiv ℝ χ z (e,v i z) ∂ρ) = 0 := by
      have K := hv.2.2 i χ hs hk ho
      simpa only [e, ρ, ← map_add, Prod.mk_add_mk, add_zero, zero_add] using K
    have J := latentHeatShift_preserves_weak_form hnI hVI e test hb hc hψ hComp hDom
    have P := weak_directional_push hS (hW i) i hψ hComp
    change (∫ z, fderiv ℝ ψ z (e,0) + fderiv ℝ ψ z (0,fieldRepresentative ξ W i z) ∂ξ) = 0
    calc
      _ = (∫ p, fderiv ℝ ψ (S p) (Pi.single i 1,0) +
          fderiv ℝ ψ (S p) (0,latentHeatVelocity b v i p) ∂ρ.prod ν) := P
      _ = 0 := by
        simpa only [S,latentPhaseMap,latentHeatShift,latentHeatVelocity, ← map_add,
          Prod.mk_add_mk, add_zero, zero_add] using J
  · rw [kineticAction_fieldRepresentative]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    change ‖velocityPushforward hS (u i j)‖^2 ≤ ∫ p, (latentHeatVelocity b v i p j)^2 ∂ρ.prod ν
    refine (velocityPushforward_norm_sq_le hS _).trans ?_
    have l2 : ‖u i j‖^2 = ∫ p, u i j p ^ 2 ∂ρ.prod ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      exact Eventually.of_forall fun p ↦ by
        change inner ℝ (u i j p) (u i j p) = (u i j p)^2
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs,sq_abs]
    refine le_of_eq (l2.trans ?_)
    apply integral_congr_ae
    filter_upwards [(hW i j).coeFn_toLp] with z hz
    change u i j z = latentHeatVelocity b v i z j at hz
    rw [hz]

theorem variable_gaussian_heat_ambient_admissible {Ω : Set (Coord d)}
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ∃ w : Fin d → Phase d q → Coord q,
      AdmissibleVelocity Ω (latentHeatKernel b κ (heatNoise q 1)) w ∧
      kineticAction Ω (latentHeatKernel b κ (heatNoise q 1)) w ≤
        ENNReal.ofReal ((1/2 : ℝ) * (∑ i : Fin d, ∑ j : Fin q,
          ∫ p, (latentHeatVelocity b v i p j)^2 ∂(phaseMeasure Ω κ).prod (heatNoise q 1))) := by
  let h1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  letI := heatNoise_probability q h1
  exact variable_heat_ambient_admissible (heatNoise_eval_memLp h1) hv hb hc

#print axioms variable_heat_ambient_admissible
#print axioms variable_gaussian_heat_ambient_admissible
end
end WassersteinHarmonicMapUniqueness
