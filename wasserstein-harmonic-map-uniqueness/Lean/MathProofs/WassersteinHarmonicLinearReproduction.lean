import MathProofs.WassersteinHarmonicKernel
import MathProofs.WassersteinLaplacianGradient
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Harmonic measure reproduces affine coordinates on actual bounded
sources. The test is cut off outside the closure before taking the weak lift. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "G" => (Lp E 2 ℒ)

theorem harmonic_compact_directional_integral_zero {Y : Type*}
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

theorem innerSL_classical_harmonic (p : E) (Ω : Set E) : HarmonicOnNhd (innerSL ℝ p) Ω := by
  have grad : gradient (innerSL ℝ p) = fun _ : E ↦ p := by
    funext x
    rw [gradient,(innerSL ℝ p).fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply p
  intro x _
  refine ⟨(innerSL ℝ p).contDiff.contDiffAt, Eventually.of_forall (fun y ↦ ?_)⟩
  rw [laplacian_eq_gradient_trace (innerSL ℝ p).contDiff y,grad]
  simp

theorem linear_reproducing_smooth_trace {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (sub : Ω ⊆ Metric.closedBall 0 B) (p : E) :
    SmoothDirichletTrace Ω ⟨fun y ↦ inner ℝ p (y:E), (innerSL ℝ p).continuous.comp
      continuous_subtype_val⟩ (innerSL ℝ p) := by
  let L := innerSL ℝ p
  obtain ⟨χ,cs,cc,C⟩ := compact_set_ambient_cutoff (isCompact_closedBall (0:E) B)
  let f (y : E) := χ y * L y
  have fs : ContDiff ℝ ∞ f := cs.mul L.contDiff
  have fc : HasCompactSupport f := cc.mul_right
  have fe : EqOn f L Ω := fun y hy ↦ by simp [f,C y (sub hy)]
  let a := smoothAmbientGraph fs fc
  have grad (y : E) (hy : y ∈ Ω) : gradient f y = p := by
    have h : f =ᶠ[𝓝 y] (⇑L) := by
      filter_upwards [oΩ.mem_nhds hy] with z hz using fe hz
    rw [gradient,h.fderiv_eq,L.fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply p
  have corr : AmbientHarmonicCorrection a (0 : zeroDirichletGraph Ω) := by
    let J (b : U × G) := inner ℝ a.val.2 b.2
    have jc : Continuous J := continuous_const.inner continuous_snd
    have gen : (smoothScalarGradientGraph Ω : Set (U × G)) ⊆ {b | J b = 0} := by
      rintro _ ⟨g,gs,gc,gsub,rfl⟩
      have jEq : J (smoothGraphPair gs gc) = ∫ y, inner ℝ (gradient f y) (gradient g y) := by
        dsimp only [J,a,smoothAmbientGraph,smoothGraphPair]
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [(smooth_gradient_l2 fs fc).coeFn_toLp,
          (smooth_gradient_l2 gs gc).coeFn_toLp] with x hx hy
        rw [hx,hy]
      change J (smoothGraphPair gs gc) = 0
      rw [jEq,← harmonic_compact_directional_integral_zero (μ := ℒ) (contDiff_infty.mp gs 1) gc p]
      apply integral_congr_ae (ae_of_all _ (fun y ↦ ?_))
      by_cases hy : y ∈ Ω
      · rw [grad y hy,real_inner_comm,gradient_inner_eq_fderiv]
      · have hys : y ∉ tsupport g := fun t ↦ hy (gsub t)
        rw [fderiv_of_notMem_tsupport ℝ hys,ContinuousLinearMap.zero_apply]
        simp [gradient,fderiv_of_notMem_tsupport ℝ hys]
    intro b
    change inner ℝ (a.val.2 + (0:G)) b.val.2 = 0
    rw [add_zero]
    exact closure_minimal gen (isClosed_eq jc continuous_const) b.property
  refine ⟨f,fs,fc,0,fun y ↦ ?_,corr,innerSL_classical_harmonic p Ω,?_⟩
  · have hb := closure_minimal sub Metric.isClosed_closedBall (frontier_subset_closure y.property)
    change L y = f y
    simp [f,C y hb]
  · have e : ambientCorrectedLift a (0 : zeroDirichletGraph Ω) = a := by
      apply Subtype.ext
      change a.val + 0 = a.val
      exact add_zero _
    change (⇑L) =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift a 0).val.1)
    rw [e]
    have al : (⇑a.val.1) =ᵐ[ℒ] f := (smooth_test_l2 fs fc).coeFn_toLp
    filter_upwards [ae_mono Measure.restrict_le_self al,ae_restrict_mem oΩ.measurableSet]
      with y v hy
    exact (fe hy).symm.trans v.symm

theorem harmonic_kernel_reproduces_inner {Ω : Set E} (oΩ : IsOpen Ω)
    {B : ℝ} (sub : Ω ⊆ Metric.closedBall 0 B) (μ : Ω → Measure (frontier Ω))
    (rep : ∀ (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
      (∫ z, f z ∂μ x) = v x) (p : E) (x : Ω) :
    (∫ z, inner ℝ p (z:E) ∂μ x) = inner ℝ p (x:E) :=
  rep x _ _ (linear_reproducing_smooth_trace oΩ sub p)

#print axioms harmonic_compact_directional_integral_zero
#print axioms innerSL_classical_harmonic
#print axioms linear_reproducing_smooth_trace
#print axioms harmonic_kernel_reproduces_inner
end
end WassersteinHarmonicMapUniqueness
