import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinL2MultiplierContinuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Smooth scalar composition in the concrete zero-boundary Sobolev graph.
No regularity of the source set is needed for this chain rule. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem dirichlet_gradient_comp {p : ℝ → ℝ} {f : E → ℝ}
    (hp : Differentiable ℝ p) (hf : Differentiable ℝ f) (x : E) :
    gradient (p ∘ f) x = deriv p (f x) • gradient f x := by
  obtain h := ((hp (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt).fderiv
  simp [gradient, h]

theorem dirichlet_smooth_comp {Ω : Set E} {p : ℝ → ℝ} {C : ℝ≥0}
    (hp : ContDiff ℝ ∞ p) (p0 : p 0 = 0) (lip : LipschitzWith C p)
    (bd : ∀ s, ‖deriv p s‖ ≤ C) (a : U × V) (ha : a ∈ smoothScalarGradientGraph Ω) :
    (lip.compLp p0 a.1, w_l2_smul (fun x ↦ deriv p (a.1 x)) a.2
      ((hp.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable a.1))
      (Eventually.of_forall fun _ ↦ bd _)) ∈ smoothScalarGradientGraph Ω := by
  obtain ⟨f,hf,hc,hs,rfl⟩ := ha
  let F := p ∘ f
  have hF : ContDiff ℝ ∞ F := hp.comp hf
  have cF : HasCompactSupport F := hc.comp_left p0
  have sF : tsupport F ⊆ Ω := by
    apply (closure_mono _).trans hs
    intro x hx
    change f x ≠ 0
    intro h
    exact hx (by simp [F, h, p0])
  refine ⟨F,hF,cF,sF,Prod.ext ?_ ?_⟩
  · apply Lp.ext
    filter_upwards [lip.coeFn_compLp p0 ((smooth_test_l2 hf hc).toLp f),
      (smooth_test_l2 hf hc).coeFn_toLp, (smooth_test_l2 hF cF).coeFn_toLp] with x a b c
    dsimp at a b c ⊢
    rw [a,b,c]
    rfl
  · apply Lp.ext
    filter_upwards [w_l2_smul_ae (fun x ↦ deriv p ((smooth_test_l2 hf hc).toLp f x)) ((smooth_gradient_l2 hf hc).toLp (gradient f)) ((hp.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun _ ↦ bd _), (smooth_test_l2 hf hc).coeFn_toLp,
      (smooth_gradient_l2 hf hc).coeFn_toLp, (smooth_gradient_l2 hF cF).coeFn_toLp] with x a b c e
    rw [a,b,c,e]
    exact (dirichlet_gradient_comp (hp.differentiable (by simp)) (hf.differentiable (by simp)) x).symm

theorem dirichlet_zero_comp {Ω : Set E} {p : ℝ → ℝ} {C : ℝ≥0}
    (hp : ContDiff ℝ ∞ p) (p0 : p 0 = 0) (lip : LipschitzWith C p)
    (bd : ∀ s, ‖deriv p s‖ ≤ C) (a : zeroDirichletGraph Ω) :
    (lip.compLp p0 a.val.1, w_l2_smul (fun x ↦ deriv p (a.val.1 x)) a.val.2
      ((hp.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable a.val.1))
      (Eventually.of_forall fun _ ↦ bd _)) ∈ zeroDirichletGraph Ω := by
  have ha : a.val ∈ closure (smoothScalarGradientGraph Ω : Set (U × V)) := a.property
  obtain ⟨s,hs,sL⟩ := mem_closure_iff_seq_limit.mp ha
  have sA : Tendsto (fun n ↦ (s n).1) atTop (𝓝 a.val.1) :=
    continuous_fst.continuousAt.tendsto.comp sL
  obtain ⟨k,hk,hkA⟩ := (tendstoInMeasure_of_tendsto_Lp sA).exists_seq_tendsto_ae
  let t (n : ℕ) := s (k n)
  have hT := sL.comp hk.tendsto_atTop
  have hU : Tendsto (fun n ↦ (t n).1) atTop (𝓝 a.val.1) :=
    continuous_fst.continuousAt.tendsto.comp hT
  have hV : Tendsto (fun n ↦ (t n).2) atTop (𝓝 a.val.2) :=
    continuous_snd.continuousAt.tendsto.comp hT
  have dp : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have mc (u : U) : AEStronglyMeasurable (fun x ↦ deriv p (u x)) ℒ :=
    dp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have bp (u : U) : ∀ᵐ x ∂ℒ, ‖deriv p (u x)‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun _ ↦ bd _
  have dlim : ∀ᵐ x ∂ℒ, Tendsto (fun n ↦ deriv p ((t n).1 x)) atTop
      (𝓝 (deriv p (a.val.1 x))) :=
    hkA.mono fun x h ↦ (dp.tendsto _).comp h
  have L1 := (lip.continuous_compLp p0).continuousAt.tendsto.comp hU
  have L2 := w_l2_smul_tendsto C.coe_nonneg (fun n ↦ mc (t n).1) (mc a.val.1)
    (fun n ↦ bp (t n).1) (bp a.val.1) dlim hV
  apply mem_closure_iff_seq_limit.mpr
  exact ⟨_, fun n ↦ dirichlet_smooth_comp hp p0 lip bd _ (hs (k n)), L1.prodMk_nhds L2⟩

#print axioms dirichlet_zero_comp
end
end WassersteinHarmonicMapUniqueness
