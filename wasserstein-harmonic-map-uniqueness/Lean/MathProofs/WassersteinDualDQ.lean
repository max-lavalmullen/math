import MathProofs.WassersteinDualShiftIdentity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Direction-dependent backward source difference quotients converge
against a joint finite phase-and-direction law. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Z I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace I]

theorem backward_source_dq_point {f : X×Z → ℝ} {p : X×Z}
    {D : X×Z →L[ℝ] ℝ} (h : HasFDerivAt f D p) (v : X) :
    Tendsto (fun t : ℝ ↦ (f (p.1-t • v,p.2)-f p)/t) (𝓝[>] 0) (𝓝 (-D (v,0))) := by
  let ζ (t : ℝ) : X×Z := (p.1-t • v,p.2)
  have z0 : ζ 0 = p := by simp [ζ]
  have hZ : HasDerivAt ζ (-v,0) 0 := by
    have h1 := (hasDerivAt_const (x:=0) p.1).sub ((hasDerivAt_id (0:ℝ)).smul_const v)
    simpa only [ζ,id,one_smul,zero_sub] using h1.prodMk (hasDerivAt_const (x:=0) p.2)
  have a := (show HasFDerivAt f D (ζ 0) by rwa [z0]).comp_hasDerivAt 0 hZ
  have eq : ((-v : X), (0:Z)) = - (v,(0:Z)) := by simp
  rw [eq,map_neg] at a
  simpa only [Function.comp_apply,zero_add,ζ,zero_smul,sub_zero,Prod.eta,smul_eq_mul,div_eq_mul_inv,mul_comm] using a.tendsto_slope_zero_right

theorem backward_source_dq_norm {f : X×Z → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (v : X) (p : X×Z) {t : ℝ} (ht : 0 < t) :
    ‖(f (p.1-t • v,p.2)-f p)/t‖ ≤ (C:ℝ)*‖v‖ := by
  have h := hf.dist_le_mul (p.1-t • v,p.2) p
  rw [Real.dist_eq,Prod.dist_eq,dist_self,dist_eq_norm,
    show p.1-t • v-p.1 = -(t • v) by abel, norm_neg,max_eq_left (norm_nonneg _),
    norm_smul,Real.norm_of_nonneg ht.le] at h
  rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg ht.le,div_le_iff₀ ht]
  nlinarith

theorem backward_source_dq_integral
    (ν : Measure (I×(X×Z))) [IsFiniteMeasure ν]
    (v : I → X) (mv : Measurable v)
    (f : I → X×Z → ℝ)
    (mf : Measurable (fun p : I×(X×Z) ↦ f p.1 p.2))
    (D : I → (X×Z) → (X×Z →L[ℝ] ℝ))
    (der : ∀ i p, HasFDerivAt (f i) (D i p) p)
    {C : ℝ≥0} (lip : ∀ᵐ p ∂ν, LipschitzWith C (f p.1))
    {R : ℝ} (hv : ∀ᵐ p ∂ν, ‖v p.1‖ ≤ R) :
    Tendsto (fun t : ℝ ↦ ∫ p : I×(X×Z),
      (f p.1 (p.2.1-t • v p.1,p.2.2)-f p.1 p.2)/t ∂ν)
      (𝓝[>] 0) (𝓝 (∫ p : I×(X×Z), -D p.1 p.2 (v p.1,0) ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (C:ℝ)*R)
  · filter_upwards with t
    have mX : Measurable (fun p : I×(X×Z) ↦ p.2.1-t • v p.1) :=
      (measurable_fst.comp measurable_snd).sub ((mv.comp measurable_fst).const_smul t)
    have mZ : Measurable (fun p : I×(X×Z) ↦ p.2.2) := measurable_snd.comp measurable_snd
    exact ((mf.comp (measurable_fst.prodMk (mX.prodMk mZ))).sub mf).div_const t |>.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hv,lip] with p hp hl
    exact (backward_source_dq_norm hl (v p.1) p.2 (show 0 < t from ht)).trans
      (mul_le_mul_of_nonneg_left hp C.coe_nonneg)
  · exact integrable_const _
  · exact ae_of_all _ (fun p ↦ backward_source_dq_point (der p.1 p.2) (v p.1))

#print axioms backward_source_dq_point
#print axioms backward_source_dq_norm
#print axioms backward_source_dq_integral
end
end WassersteinHarmonicMapUniqueness
