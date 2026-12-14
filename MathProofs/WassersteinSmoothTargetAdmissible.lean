import MathProofs.WassersteinSmoothTargetWeak
import MathProofs.WassersteinWeakFieldPush
import MathProofs.WassersteinKineticMinimum
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Smooth target maps contract the actual phase kinetic action if their
coordinate derivatives contract the Euclidean square sum. -/
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ContDiff ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ}

theorem phaseMeasure_map_target {Ω : Set (Coord d)} {κ : Kernel (Coord d) (Coord q)}
    [IsMarkovKernel κ] {Q : Coord q → Coord q} (hQ : Measurable Q) :
    phaseMeasure Ω (κ.map Q) =
      (phaseMeasure Ω κ).map (fun z ↦ (z.1,Q z.2)) := by
  haveI := Kernel.IsMarkovKernel.map κ hQ
  have HM : Measurable (fun z : Phase d q ↦ (z.1,Q z.2)) :=
    measurable_fst.prodMk (hQ.comp measurable_snd)
  ext s hs
  rw [phaseMeasure,Measure.compProd_apply hs,Measure.map_apply HM hs,
    phaseMeasure,Measure.compProd_apply (HM hs)]
  apply lintegral_congr
  intro x
  rw [Kernel.map_apply _ hQ, Measure.map_apply hQ (measurable_prodMk_left hs)]
  rfl

theorem smooth_target_map_admissible {Ω : Set (Coord d)} {κ : Kernel (Coord d) (Coord q)}
    [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {Q : Coord q → Coord q} (hQ : ContDiff ℝ ∞ Q) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ Q y‖ ≤ M)
    (hK : ∀ y w, (∑ j : Fin q, (fderiv ℝ Q y w j)^2) ≤ ∑ j : Fin q,(w j)^2) :
    ∃ w : Fin d → Phase d q → Coord q, AdmissibleVelocity Ω (κ.map Q) w ∧
      kineticAction Ω (κ.map Q) w ≤ kineticAction Ω κ v := by
  let ρ := phaseMeasure Ω κ
  let ξ := phaseMeasure Ω (κ.map Q)
  let S (z : Phase d q) := (z.1,Q z.2)
  have hS : MeasurePreserving S ρ ξ :=
    ⟨measurable_fst.prodMk (hQ.continuous.measurable.comp measurable_snd),
      (phaseMeasure_map_target hQ.continuous.measurable).symm⟩
  haveI : IsFiniteMeasure ξ := by rw [← hS.map_eq]; infer_instance
  let Z (i : Fin d) (z : Phase d q) := fderiv ℝ Q z.2 (v i z)
  have hvL (i : Fin d) : MemLp (v i) 2 ρ :=
    MemLp.of_eval (fun j ↦ admissible_coordinate_memLp hv i j)
  have cD : Continuous (fun z : Phase d q ↦ fderiv ℝ Q z.2) :=
    (hQ.continuous_fderiv (by simp)).comp continuous_snd
  have hzL (i : Fin d) : MemLp (Z i) 2 ρ := by
    refine (hvL i).of_le_mul (c := M)
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (cD.aestronglyMeasurable.prodMk (hvL i).aestronglyMeasurable)) ?_
    exact Eventually.of_forall (fun z ↦ ((fderiv ℝ Q z.2).le_opNorm (v i z)).trans
      (mul_le_mul_of_nonneg_right (hM z.2) (norm_nonneg _)))
  have hZ (i : Fin d) (j : Fin q) : MemLp (fun z ↦ Z i z j) 2 ρ := (hzL i).eval j
  let u (i : Fin d) (j : Fin q) := (hZ i j).toLp (fun z ↦ Z i z j)
  let B : HilbertField ξ := WithLp.toLp 2 (fun p : Fin d × Fin q ↦ velocityPushforward hS (u p.1 p.2))
  refine ⟨fieldRepresentative ξ B, ⟨fieldRepresentative_measurable ξ B,?_ ,?_⟩,?_⟩
  · rw [kineticAction_fieldRepresentative]; exact ENNReal.ofReal_lt_top
  · intro i ψ hψ hC hΩ
    let e : Coord d := Pi.single i 1
    let W (z : Phase d q) := (e, v i z)
    have hWI : Integrable W ρ := (integrable_const e).prodMk ((hvL i).integrable (by norm_num))
    have H (χ : Phase d q → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
        (hχΩ : tsupport χ ⊆ Ω ×ˢ univ) :
        (∫ z, fderiv ℝ χ z (W z) ∂ρ) = 0 := by
      simpa only [W,e,ρ,← map_add,Prod.mk_add_mk,add_zero,zero_add] using
        hv.2.2 i χ hχ hc hχΩ
    have K := smooth_target_map_weak hWI H hQ hM hψ hC hΩ
    have P := weak_directional_push hS (hZ i) i hψ hC
    change (∫ z, fderiv ℝ ψ z (e,0) + fderiv ℝ ψ z (0,fieldRepresentative ξ B i z) ∂ξ) = 0
    calc
      _ = (∫ z, fderiv ℝ ψ (S z) (Pi.single i 1,0) + fderiv ℝ ψ (S z) (0,Z i z) ∂ρ) := P
      _ = 0 := by
        simpa only [S,Z,W,e,← map_add,Prod.mk_add_mk,add_zero,zero_add] using K
  · let F (z : Phase d q) : ℝ := ∑ i : Fin d, ∑ j : Fin q, (v i z j)^2
    let G (z : Phase d q) : ℝ := ∑ i : Fin d, ∑ j : Fin q, (Z i z j)^2
    have hJ (i : Fin d) (j : Fin q) := admissible_coordinate_memLp hv i j
    have IF : Integrable F ρ := integrable_finset_sum _ (fun i _ ↦ integrable_finset_sum _
      (fun j _ ↦ (memLp_two_iff_integrable_sq (hJ i j).aestronglyMeasurable).mp (hJ i j)))
    have IG : Integrable G ρ := integrable_finset_sum _ (fun i _ ↦ integrable_finset_sum _
      (fun j _ ↦ (memLp_two_iff_integrable_sq (hZ i j).aestronglyMeasurable).mp (hZ i j)))
    have P (i : Fin d) : Integrable (fun z : Phase d q ↦ ∑ j : Fin q, (Z i z j)^2) ρ :=
      integrable_finset_sum _ (fun j _ ↦ (memLp_two_iff_integrable_sq (hZ i j).aestronglyMeasurable).mp (hZ i j))
    have A : ‖B‖^2 ≤ ∫ z, G z ∂ρ := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, integral_finset_sum _ (fun i _ ↦ P i)]
      apply Finset.sum_le_sum
      intro i _
      rw [integral_finset_sum _ (fun j _ ↦ (memLp_two_iff_integrable_sq (hZ i j).aestronglyMeasurable).mp (hZ i j))]
      apply Finset.sum_le_sum
      intro j _
      change ‖velocityPushforward hS (u i j)‖^2 ≤ ∫ p, (Z i p j)^2 ∂ρ
      refine (velocityPushforward_norm_sq_le hS _).trans ?_
      refine le_of_eq ((l2_norm_sq_eq_integral ρ (u i j)).trans ?_)
      apply integral_congr_ae
      filter_upwards [(hZ i j).coeFn_toLp] with z hz
      change u i j z = Z i z j at hz
      rw [hz]
    have F0 : ∀ᵐ z ∂ρ, 0 ≤ F z :=
      Eventually.of_forall (fun z ↦ Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ sq_nonneg _)))
    have hh : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [kineticAction_fieldRepresentative]
    change ENNReal.ofReal ((1/2:ℝ)*‖B‖^2) ≤ (1/2:ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (F z) ∂ρ
    rw [← ofReal_integral_eq_lintegral_ofReal IF F0, ← hh, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (A.trans (integral_mono IG IF (fun z ↦ Finset.sum_le_sum (fun i _ ↦ hK z.2 (v i z))))) (by norm_num))

#print axioms smooth_target_map_admissible
end
end WassersteinHarmonicMapUniqueness
