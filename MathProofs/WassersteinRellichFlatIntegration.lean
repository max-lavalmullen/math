import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathProofs.WassersteinGraphShear
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact flat half-space integration for compact smooth coordinate
fluxes, using projective compactness, Fubini, and the one-dimensional
fundamental theorem of calculus. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
local notation "P" => X × ℝ
local notation "ℒ" => (volume : Measure ℝ)

theorem compactSupport_prod_section_left {f : P → ℝ} (fc : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun x ↦ f (x,t)) := by
  have K : IsCompact (Prod.fst '' tsupport f) := fc.isCompact.image continuous_fst
  apply K.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ K.isClosed
  intro x hx
  exact ⟨(x,t),subset_tsupport f (show (x,t) ∈ Function.support f from hx),rfl⟩

theorem compactSupport_prod_section_right {f : P → ℝ} (fc : HasCompactSupport f) (x : X) :
    HasCompactSupport (fun t ↦ f (x,t)) := by
  have K : IsCompact (Prod.snd '' tsupport f) := fc.isCompact.image continuous_snd
  apply K.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ K.isClosed
  intro t ht
  exact ⟨(x,t),subset_tsupport f (show (x,t) ∈ Function.support f from ht),rfl⟩

theorem fderiv_prod_section_left {f : P → ℝ} {x : X} {t : ℝ}
    (hd : DifferentiableAt ℝ f (x,t)) (e : X) :
    fderiv ℝ (fun y ↦ f (y,t)) x e = fderiv ℝ f (x,t) (e,0) := by
  have H := hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (x:=x) t))
  exact congrArg (fun L : X →L[ℝ] ℝ ↦ L e) H.fderiv

theorem deriv_prod_section_right {f : P → ℝ} {x : X} {t : ℝ}
    (hd : DifferentiableAt ℝ f (x,t)) :
    deriv (fun s ↦ f (x,s)) t = fderiv ℝ f (x,t) (0,1) := by
  have H := hd.hasFDerivAt.comp t ((hasFDerivAt_const (x:=t) x).prodMk (hasFDerivAt_id t))
  exact H.hasDerivAt.deriv

private theorem flat_compact_directional_integral_zero {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.IsAddHaarMeasure]
    {f : Y → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (e : Y) :
    (∫ x, fderiv ℝ f x e ∂μ) = 0 := by
  have C : Continuous (fun x ↦ fderiv ℝ f x e) :=
    (hf.continuous_fderiv le_rfl).clm_apply continuous_const
  have K : HasCompactSupport (fun x ↦ fderiv ℝ f x e) :=
    (hfc.fderiv ℝ).comp_left (g:=fun A : Y →L[ℝ] ℝ ↦ A e) (by simp)
  have I := C.integrable_of_hasCompactSupport K (μ:=μ)
  have J := hf.continuous.integrable_of_hasCompactSupport hfc (μ:=μ)
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=fun _ : Y ↦ (1:ℝ))
    (g:=f) (v:=e) (μ:=μ) (by simp) (by simpa using I) (by simpa using J)
    (differentiable_const (1:ℝ)) (hf.differentiable le_rfl)

variable (μ : Measure X) [μ.IsAddHaarMeasure]

theorem flat_halfspace_horizontal_derivative_integral_zero {f : P → ℝ}
    (fs : ContDiff ℝ 1 f) (fc : HasCompactSupport f) (e : X) :
    (∫ z in (univ : Set X) ×ˢ Ioi (0:ℝ), fderiv ℝ f z (e,0) ∂μ.prod ℒ) = 0 := by
  let h (z : P) := fderiv ℝ f z (e,0)
  have hc : Continuous h := (fs.continuous_fderiv le_rfl).clm_apply continuous_const
  have i : Integrable h (μ.prod ℒ) := hc.integrable_of_hasCompactSupport (fc.fderiv_apply ℝ _)
  rw [← setIntegral_prod_swap (univ : Set X) (Ioi 0) h]
  rw [setIntegral_prod (fun z : ℝ × X ↦ h z.swap) i.swap.integrableOn]
  simp only [setIntegral_univ,Prod.swap_prod_mk]
  have e0 (t : ℝ) : (∫ x : X, h (x,t) ∂μ) = 0 := by
    have ss : ContDiff ℝ 1 (fun x ↦ f (x,t)) := fs.comp (contDiff_id.prodMk contDiff_const)
    have sc := compactSupport_prod_section_left fc t
    have E (x : X) : h (x,t) = fderiv ℝ (fun y ↦ f (y,t)) x e :=
      (fderiv_prod_section_left (fs.differentiable le_rfl (x,t)) e).symm
    simp_rw [E]
    exact flat_compact_directional_integral_zero ss sc e
  simp_rw [e0,integral_zero]

theorem flat_halfspace_vertical_derivative_integral {f : P → ℝ}
    (fs : ContDiff ℝ 1 f) (fc : HasCompactSupport f) :
    (∫ z in (univ : Set X) ×ˢ Ioi (0:ℝ), fderiv ℝ f z (0,1) ∂μ.prod ℒ) =
      -(∫ x : X, f (x,0) ∂μ) := by
  let h (z : P) := fderiv ℝ f z (0,1)
  have hc : Continuous h := (fs.continuous_fderiv le_rfl).clm_apply continuous_const
  have i : Integrable h (μ.prod ℒ) := hc.integrable_of_hasCompactSupport (fc.fderiv_apply ℝ _)
  rw [setIntegral_prod h i.integrableOn]
  simp only [setIntegral_univ]
  have e0 (x : X) : (∫ t in Ioi (0:ℝ), h (x,t) ∂ℒ) = -f (x,0) := by
    have ss : ContDiff ℝ 1 (fun t ↦ f (x,t)) := fs.comp (contDiff_const.prodMk contDiff_id)
    have sc := compactSupport_prod_section_right fc x
    have E (t : ℝ) : h (x,t) = deriv (fun s ↦ f (x,s)) t :=
      (deriv_prod_section_right (fs.differentiable le_rfl (x,t))).symm
    simp_rw [E]
    exact sc.integral_Ioi_deriv_eq ss 0
  simp_rw [e0,integral_neg]

#print axioms flat_halfspace_horizontal_derivative_integral_zero
#print axioms flat_halfspace_vertical_derivative_integral
end
end WassersteinHarmonicMapUniqueness
