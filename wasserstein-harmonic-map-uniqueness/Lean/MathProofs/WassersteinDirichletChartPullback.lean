import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinBoundedFiberLp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! The exact zero-Dirichlet graph is stable under bounded-derivative
smooth measure-preserving changes of coordinates. -/
open MeasureTheory Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem gradient_pullback_formula {C : E → E} {f : E → ℝ} {x : E}
    (hc : DifferentiableAt ℝ C x) (hf : DifferentiableAt ℝ f (C x)) :
    gradient (f ∘ C) x = (fderiv ℝ C x).adjoint (gradient f (C x)) := by
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left,gradient_inner_eq_fderiv,gradient_inner_eq_fderiv,
    fderiv_comp x hf hc,ContinuousLinearMap.comp_apply]

def chartFiber (C : E → E) (x : E) : E →L[ℝ] E :=
  (fderiv ℝ C x).adjoint

theorem chartFiber_bound {C : E → E} {B : ℝ} (b : ∀ x, ‖fderiv ℝ C x‖ ≤ B) :
    ∀ x u, ‖chartFiber C x u‖ ≤ B * ‖u‖ := by
  intro x u
  exact ((chartFiber C x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (by simpa [chartFiber] using b x) (norm_nonneg _))

set_option maxHeartbeats 1250000 in
theorem chartFiber_aesm {C : E → E} (cs : ContDiff ℝ ∞ C) (f : V) :
    AEStronglyMeasurable (fun z => chartFiber C z (f z)) ℒ := by
  have h : Continuous (chartFiber C) := (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp
    (cs.continuous_fderiv (by simp))
  let L : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E).flip
  have Q := L.aestronglyMeasurable_comp₂ (μ := ℒ) h.aestronglyMeasurable (Lp.aestronglyMeasurable f)
  exact Q

def chartGraphPull (C : E ≃ₜ E) (cs : ContDiff ℝ ∞ (C : E → E))
    (cm : MeasurePreserving C ℒ ℒ) {B : ℝ} (b : ∀ x, ‖fderiv ℝ C x‖ ≤ B) :
    U × V → U × V :=
  fun a => (Lp.compMeasurePreserving C cm a.1,
    boundedFiberLp (chartFiber C) (chartFiber_aesm cs) (chartFiber_bound b)
      (Lp.compMeasurePreserving C cm a.2))

theorem chartGraphPull_continuous (C : E ≃ₜ E) (cs : ContDiff ℝ ∞ (C : E → E))
    (cm : MeasurePreserving C ℒ ℒ) {B : ℝ} (b : ∀ x, ‖fderiv ℝ C x‖ ≤ B) :
    Continuous (chartGraphPull C cs cm b) := by
  apply Continuous.prodMk
  · exact (Lp.isometry_compMeasurePreserving cm).continuous.comp continuous_fst
  · exact (boundedFiberLp (chartFiber C) (chartFiber_aesm cs) (chartFiber_bound b)).continuous.comp
      ((Lp.isometry_compMeasurePreserving cm).continuous.comp continuous_snd)

theorem chartGraphPull_scalar_ae (C : E ≃ₜ E) (cs : ContDiff ℝ ∞ (C : E → E))
    (cm : MeasurePreserving C ℒ ℒ) {B : ℝ} (b : ∀ x, ‖fderiv ℝ C x‖ ≤ B) (a : U × V) :
    ⇑(chartGraphPull C cs cm b a).1 =ᵐ[ℒ] (fun x => a.1 (C x)) :=
  Lp.coeFn_compMeasurePreserving a.1 cm

theorem chartGraphPull_gradient_ae (C : E ≃ₜ E) (cs : ContDiff ℝ ∞ (C : E → E))
    (cm : MeasurePreserving C ℒ ℒ) {B : ℝ} (b : ∀ x, ‖fderiv ℝ C x‖ ≤ B) (a : U × V) :
    ⇑(chartGraphPull C cs cm b a).2 =ᵐ[ℒ] (fun x => chartFiber C x (a.2 (C x))) := by
  filter_upwards [boundedFiberLp_coe (chartFiber C) (chartFiber_aesm cs) (chartFiber_bound b)
    (Lp.compMeasurePreserving C cm a.2),Lp.coeFn_compMeasurePreserving a.2 cm] with x hx hy
  exact hx.trans (congrArg (chartFiber C x) hy)

theorem chartGraphPull_smooth (C : E ≃ₜ E) (cs : ContDiff ℝ ∞ (C : E → E))
    (cm : MeasurePreserving C ℒ ℒ) {B : ℝ} (b : ∀ x, ‖fderiv ℝ C x‖ ≤ B)
    {Ω : Set E} {a : U × V} (ha : a ∈ smoothScalarGradientGraph Ω) :
    chartGraphPull C cs cm b a ∈ smoothScalarGradientGraph (C ⁻¹' Ω) := by
  obtain ⟨f,fs,fc,fΩ,rfl⟩ := ha
  let g := f ∘ C
  have gs : ContDiff ℝ ∞ g := fs.comp cs
  have gc : HasCompactSupport g := fc.comp_homeomorph C
  have gΩ : tsupport g ⊆ C ⁻¹' Ω := by
    change closure (C ⁻¹' Function.support f) ⊆ _
    exact C.preimage_closure _ ▸ preimage_mono fΩ
  refine ⟨g,gs,gc,gΩ,?_⟩
  apply Prod.ext <;> apply Lp.ext
  · filter_upwards [chartGraphPull_scalar_ae C cs cm b
      ((smooth_test_l2 fs fc).toLp f,(smooth_gradient_l2 fs fc).toLp (gradient f)),
      cm.quasiMeasurePreserving.ae (smooth_test_l2 fs fc).coeFn_toLp,
      (smooth_test_l2 gs gc).coeFn_toLp] with x hx hy hz
    exact hx.trans (hy.trans hz.symm)
  · filter_upwards [chartGraphPull_gradient_ae C cs cm b
      ((smooth_test_l2 fs fc).toLp f,(smooth_gradient_l2 fs fc).toLp (gradient f)),
      cm.quasiMeasurePreserving.ae (smooth_gradient_l2 fs fc).coeFn_toLp,
      (smooth_gradient_l2 gs gc).coeFn_toLp] with x hx hy hz
    rw [hx,hy,hz,gradient_pullback_formula (cs.differentiable (by simp) x)
      (fs.differentiable (by simp) (C x))]
    rfl

theorem chartGraphPull_zeroDirichlet (C : E ≃ₜ E) (cs : ContDiff ℝ ∞ (C : E → E))
    (cm : MeasurePreserving C ℒ ℒ) {B : ℝ} (b : ∀ x, ‖fderiv ℝ C x‖ ≤ B)
    {Ω : Set E} (a : zeroDirichletGraph Ω) :
    chartGraphPull C cs cm b a.val ∈ zeroDirichletGraph (C ⁻¹' Ω) := by
  have hc : IsClosed ((chartGraphPull C cs cm b) ⁻¹'
      (zeroDirichletGraph (C ⁻¹' Ω) : Set (U × V))) :=
    (zeroDirichletGraph_closed _).preimage (chartGraphPull_continuous C cs cm b)
  have hm : (smoothScalarGradientGraph Ω : Set (U × V)) ⊆
      (chartGraphPull C cs cm b) ⁻¹' (zeroDirichletGraph (C ⁻¹' Ω) : Set (U × V)) := by
    intro x hx
    change chartGraphPull C cs cm b x ∈ closure (smoothScalarGradientGraph (C ⁻¹' Ω) : Set (U × V))
    exact subset_closure (chartGraphPull_smooth C cs cm b hx)
  exact closure_minimal hm hc a.property

#print axioms chartGraphPull_zeroDirichlet
#print axioms chartGraphPull_gradient_ae
end
end WassersteinHarmonicMapUniqueness
