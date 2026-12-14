import MathProofs.WassersteinGraphFoldTransport
import MathProofs.WassersteinLipschitzWeakGradient

/-! The reflected extension of a smooth compact scalar lift has actual
weak gradient; its global graph norm is controlled by the strictly
interior scalar and gradient norms of the original lift. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem smooth_compact_lipschitz {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨C,hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
  have C₀ := (norm_nonneg (fderiv ℝ f 0)).trans (hC 0)
  exact ⟨⟨C,C₀⟩,lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) hC⟩

theorem gradient_comp_lipschitz_bound {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    {f : E → ℝ} (hf : Differentiable ℝ f) :
    ∀ᵐ x ∂ℒ, ‖gradient (f ∘ F) x‖ ≤ (K:ℝ)*‖gradient f (F x)‖ := by
  filter_upwards [hF.ae_differentiableAt (μ := ℒ)] with x hx
  change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (f ∘ F) x)‖ ≤
    (K:ℝ)*‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f (F x))‖
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, fderiv_comp x (hf (F x)) hx]
  apply ((fderiv ℝ f (F x)).opNorm_comp_le (fderiv ℝ F x)).trans
  rw [mul_comm (K:ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg _)

theorem graphFold_integral_double {F : E → E} (hF : Measurable F) {S : Set E}
    (mapF : (ℒ).map F = (2:ℝ≥0∞) • (ℒ).restrict S) {u : E → ℝ} (m : Measurable u) :
    (∫ x, u (F x)) = 2 * (∫ x in S, u x) := by
  rw [← integral_map hF.aemeasurable m.aestronglyMeasurable, mapF, integral_smul_measure]
  norm_num [smul_eq_mul]

theorem folded_compact_smooth_graph {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    {S : Set E} (mapF : (ℒ).map F = (2:ℝ≥0∞) • (ℒ).restrict S)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hcF : HasCompactSupport (f ∘ F)) :
    ∃ (a : MemLp (f ∘ F) 2 ℒ) (b : MemLp (gradient (f ∘ F)) 2 ℒ),
      (a.toLp _,b.toLp _) ∈ zeroDirichletGraph (Set.univ : Set E) ∧
      ‖a.toLp (f ∘ F)‖^2 = 2*(∫ x in S, (f x)^2) ∧
      ‖b.toLp (gradient (f ∘ F))‖^2 ≤ 2*(K:ℝ)^2*(∫ x in S, ‖gradient f x‖^2) := by
  obtain ⟨C,hC⟩ := smooth_compact_lipschitz hf hc
  have lip := hC.comp hF
  let a := lip.continuous.memLp_of_hasCompactSupport (p := (2:ℝ≥0∞)) (μ := ℒ) hcF
  let b := compact_lipschitz_gradient_memLp lip hcF
  refine ⟨a,b,ambient_graph_mem_of_compact_lipschitz lip hcF,?_,?_⟩
  · rw [w_l2_norm_sq]
    simp only [Real.norm_eq_abs,sq_abs,Function.comp_def]
    exact graphFold_integral_double hF.continuous.measurable mapF (hf.continuous.measurable.pow_const 2)
  · rw [w_l2_norm_sq]
    have m : Measurable (fun x ↦ ‖gradient f x‖^2) := (gradient_measurable f).norm.pow_const 2
    have integ : Integrable (fun x ↦ ‖gradient f (F x)‖^2) ℒ := by
      have I : Integrable (fun x ↦ ‖gradient f x‖^2) ((ℒ).map F) := by
        rw [mapF]
        exact ((smooth_gradient_l2 hf hc).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).integrableOn.smul_measure
          (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
      exact I.comp_measurable hF.continuous.measurable
    have P := integral_mono_ae (b.integrable_norm_pow (by decide : (2:ℕ) ≠ 0))
      (integ.const_mul ((K:ℝ)^2)) ((gradient_comp_lipschitz_bound hF (hf.differentiable (by simp))).mono
         fun x hx ↦ by
           change ‖gradient (f ∘ F) x‖^2 ≤ (K:ℝ)^2*‖gradient f (F x)‖^2
           rw [← mul_pow]
           exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    rw [integral_const_mul,graphFold_integral_double hF.continuous.measurable mapF m] at P
    linarith only [P]

#print axioms gradient_comp_lipschitz_bound
#print axioms folded_compact_smooth_graph
end
end WassersteinHarmonicMapUniqueness
