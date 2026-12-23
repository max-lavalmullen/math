import MathProofs.WassersteinHarmonicMapUniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! Compact spatial regularization of an L¹ velocity flux can be
differentiated in every target direction against the original phase law. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {Z : Type*} [MeasurableSpace Z]
local notation "Y" => Coord q

theorem convolved_flux_directional_derivative {ρ : Measure (Z×Y)} {w : Z×Y → ℝ}
    (iw : Integrable w ρ) {χ : Y → ℝ} (χs : ContDiff ℝ 1 χ) (χc : HasCompactSupport χ)
    (x z : Y) :
    HasDerivAt (fun t : ℝ ↦ ∫ p, χ (x+t • z-p.2)*w p ∂ρ)
      (∫ p, fderiv ℝ χ (x-p.2) z*w p ∂ρ) 0 := by
  let F (t : ℝ) (p : Z×Y) := χ (x+t • z-p.2)*w p
  let D (t : ℝ) (p : Z×Y) := fderiv ℝ χ (x+t • z-p.2) z*w p
  have cd := χs.continuous_fderiv le_rfl
  obtain ⟨C,hC⟩ := χs.continuous.bounded_above_of_compact_support χc
  obtain ⟨L,hL⟩ := cd.bounded_above_of_compact_support (χc.fderiv ℝ)
  have m (t : ℝ) : Measurable (fun p : Z×Y ↦ x+t • z-p.2) :=
    measurable_const.sub measurable_snd
  have iF (t : ℝ) : Integrable (F t) ρ :=
    iw.bdd_mul ((χs.continuous.measurable.comp (m t)).aestronglyMeasurable) ⟨C,fun p ↦ hC _⟩
  have cZ : Continuous (fun y : Y ↦ fderiv ℝ χ y z) := cd.clm_apply continuous_const
  have mD : AEStronglyMeasurable (D 0) ρ :=
    (cZ.measurable.comp (m 0)).aestronglyMeasurable.mul iw.aestronglyMeasurable
  have bD (t : ℝ) (p : Z×Y) : ‖D t p‖ ≤ (max L 0*‖z‖)*‖w p‖ := by
    rw [show D t p = _ from rfl,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact ((fderiv ℝ χ (x+t • z-p.2)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((hL _).trans (le_max_left _ _)) (norm_nonneg _))
  have hd (t : ℝ) (p : Z×Y) : HasDerivAt (fun r ↦ F r p) (D t p) t := by
    simpa only [F,D,id_eq,Function.comp_apply,one_smul] using
      (((χs.differentiable (by simp) (x+t • z-p.2)).hasFDerivAt.comp_hasDerivAt t
        ((((hasDerivAt_id t).smul_const z).const_add x).sub_const p.2))).mul_const (w p)
  have R := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ρ) (F:=F) (F':=D)
    (x₀:=0) (ε:=1) (bound:=fun p ↦ (max L 0*‖z‖)*‖w p‖) one_pos
    (Eventually.of_forall (fun t ↦ (iF t).aestronglyMeasurable))
    (iF 0) mD (ae_of_all _ (fun p t _ ↦ bD t p)) (iw.norm.const_mul _)
    (ae_of_all _ (fun p t _ ↦ hd t p))).2
  simpa only [F,D,zero_smul,add_zero] using R

theorem spatial_flux_divergence_is_convolved_directional_action
    {ρ : Measure (Z×Y)} {W : Z×Y → Y} (iW : Integrable W ρ)
    {χ : Y → ℝ} (χs : ContDiff ℝ 1 χ) (χc : HasCompactSupport χ) (x : Y) :
    (∑ j : Fin q, deriv (fun t : ℝ ↦
      ∫ p, χ (x+t • (Pi.single j 1 : Y)-p.2)*W p j ∂ρ) 0) =
        ∫ p, fderiv ℝ χ (x-p.2) (W p) ∂ρ := by
  let D (j : Fin q) (p : Z×Y) := fderiv ℝ χ (x-p.2) (Pi.single j 1) * W p j
  have iw (j : Fin q) : Integrable (fun p ↦ W p j) ρ :=
    (ContinuousLinearMap.proj (R:=ℝ) j).integrable_comp iW
  have df := χs.continuous_fderiv le_rfl
  obtain ⟨L,hL⟩ := df.bounded_above_of_compact_support (χc.fderiv ℝ)
  have iflux (j : Fin q) : Integrable (D j) ρ := by
    have cD : Continuous (fun z : Y ↦ fderiv ℝ χ z (Pi.single j 1)) :=
      df.clm_apply continuous_const
    have hM : Measurable (fun p : Z×Y ↦ fderiv ℝ χ (x-p.2) (Pi.single j 1)) :=
      cD.measurable.comp (measurable_const.sub measurable_snd)
    exact (iw j).bdd_mul hM.aestronglyMeasurable
      ⟨max L 0 * ‖(Pi.single j 1 : Y)‖,fun p ↦
        ((fderiv ℝ χ (x-p.2)).le_opNorm (Pi.single j 1)).trans
          (mul_le_mul_of_nonneg_right ((hL _).trans (le_max_left _ _)) (norm_nonneg _))⟩
  have eq (j : Fin q) : deriv (fun t : ℝ ↦
      ∫ p, χ (x+t • (Pi.single j 1 : Y)-p.2)*W p j ∂ρ) 0 = ∫ p, D j p ∂ρ :=
    (convolved_flux_directional_derivative (iw j) χs χc x (Pi.single j 1)).deriv
  simp_rw [eq]
  rw [← integral_finset_sum _ (fun j _ ↦ iflux j)]
  apply integral_congr_ae
  refine ae_of_all _ (fun p ↦ ?_)
  have b : (∑ j, W p j • (Pi.single j 1 : Y)) = W p := by
    ext j
    simp [Pi.single_apply,Finset.sum_apply]
  calc
    (∑ j, D j p) =
      fderiv ℝ χ (x-p.2) (∑ j, W p j • (Pi.single j 1 : Y)) := by
      simp only [D,_root_.map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [b]

theorem reversed_spatial_observable_derivative {χ : Y → ℝ} (χs : ContDiff ℝ 1 χ)
    (x y v : Y) :
    fderiv ℝ (fun u : Y ↦ χ (x-u)) y v = -fderiv ℝ χ (x-y) v := by
  have hd := ((χs.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub x)).fderiv
  rw [show (fun u : Y ↦ χ (x-u)) = χ ∘ (fun u : Y ↦ x-u) from rfl, hd]
  simp

theorem spatial_flux_divergence_matches_reversed_test
    {ρ : Measure (Z×Y)} {W : Z×Y → Y} (iW : Integrable W ρ)
    {χ : Y → ℝ} (χs : ContDiff ℝ 1 χ) (χc : HasCompactSupport χ) (x : Y) :
    (∫ p, fderiv ℝ (fun u : Y ↦ χ (x-u)) p.2 (W p) ∂ρ) =
      -(∑ j : Fin q, deriv (fun t : ℝ ↦
        ∫ p, χ (x+t • (Pi.single j 1 : Y)-p.2)*W p j ∂ρ) 0) := by
  simp_rw [reversed_spatial_observable_derivative χs]
  rw [integral_neg,spatial_flux_divergence_is_convolved_directional_action iW χs χc x]

#print axioms convolved_flux_directional_derivative
#print axioms spatial_flux_divergence_is_convolved_directional_action
#print axioms reversed_spatial_observable_derivative
#print axioms spatial_flux_divergence_matches_reversed_test
end
end WassersteinHarmonicMapUniqueness
 
