import MathProofs.WassersteinDirichletComposition

/-! A smooth nonnegative offset need not vanish at the boundary.
The positive detector of the weak state minus that offset still has zero
Dirichlet data: outside each smooth state's compact support the offset
keeps the detector at zero, and one passes to the graph closure. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

def w_smooth_pair (w : E → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) : U × V :=
  ((smooth_test_l2 hw hc).toLp w, (smooth_gradient_l2 hw hc).toLp (gradient w))

def w_comp_pair {p : ℝ → ℝ} {C : ℝ≥0} (hp : ContDiff ℝ ∞ p) (p0 : p 0 = 0)
    (lip : LipschitzWith C p) (bd : ∀ s, ‖deriv p s‖ ≤ C) (a : U × V) : U × V :=
  (lip.compLp p0 a.1, w_l2_smul (fun x ↦ deriv p (a.1 x)) a.2
    ((hp.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable a.1))
    (Eventually.of_forall fun _ ↦ bd _))

theorem w_comp_pair_subseq {p : ℝ → ℝ} {C : ℝ≥0} (hp : ContDiff ℝ ∞ p) (p0 : p 0 = 0)
    (lip : LipschitzWith C p) (bd : ∀ s, ‖deriv p s‖ ≤ C)
    {s : ℕ → U × V} {v : U × V} (h : Tendsto s atTop (𝓝 v)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n ↦ w_comp_pair hp p0 lip bd (s (k n)))
      atTop (𝓝 (w_comp_pair hp p0 lip bd v)) := by
  have sA : Tendsto (fun n ↦ (s n).1) atTop (𝓝 v.1) :=
    continuous_fst.continuousAt.tendsto.comp h
  obtain ⟨k,hk,hkA⟩ := (tendstoInMeasure_of_tendsto_Lp sA).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  let t (n : ℕ) := s (k n)
  have hT := h.comp hk.tendsto_atTop
  have hU : Tendsto (fun n ↦ (t n).1) atTop (𝓝 v.1) :=
    continuous_fst.continuousAt.tendsto.comp hT
  have hV : Tendsto (fun n ↦ (t n).2) atTop (𝓝 v.2) :=
    continuous_snd.continuousAt.tendsto.comp hT
  have dp : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have mc (u : U) : AEStronglyMeasurable (fun x ↦ deriv p (u x)) ℒ :=
    dp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have bp (u : U) : ∀ᵐ x ∂ℒ, ‖deriv p (u x)‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun _ ↦ bd _
  have dlim : ∀ᵐ x ∂ℒ, Tendsto (fun n ↦ deriv p ((t n).1 x)) atTop
      (𝓝 (deriv p (v.1 x))) :=
    hkA.mono fun x e ↦ (dp.tendsto _).comp e
  exact ((lip.continuous_compLp p0).continuousAt.tendsto.comp hU).prodMk_nhds
    (w_l2_smul_tendsto C.coe_nonneg (fun n ↦ mc (t n).1) (mc v.1)
      (fun n ↦ bp (t n).1) (bp v.1) dlim hV)

theorem w_comp_pair_smooth_offset {Ω : Set E} {p : ℝ → ℝ} {C : ℝ≥0}
    (hp : ContDiff ℝ ∞ p) (p0 : p 0 = 0) (lip : LipschitzWith C p)
    (bd : ∀ s, ‖deriv p s‖ ≤ C) (hsign : ∀ s ≤ 0, p s = 0)
    (w : E → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (w₀ : ∀ x, 0 ≤ w x) (a : U × V) (ha : a ∈ smoothScalarGradientGraph Ω) :
    w_comp_pair hp p0 lip bd (a - w_smooth_pair w hw hc) ∈ smoothScalarGradientGraph Ω := by
  obtain ⟨f,hf,hcf,hs,rfl⟩ := ha
  let a := w_smooth_pair f hf hcf - w_smooth_pair w hw hc
  change w_comp_pair hp p0 lip bd a ∈ _
  let F := p ∘ (f-w)
  have hD : ContDiff ℝ ∞ (f-w) := hf.sub hw
  have hF : ContDiff ℝ ∞ F := hp.comp hD
  have incl : Function.support F ⊆ Function.support f := by
    intro x hx
    by_contra h
    have z : f x = 0 := not_not.mp h
    exact hx (hsign _ (by change f x - w x ≤ 0; rw [z]; linarith [w₀ x]))
  have incl' : tsupport F ⊆ tsupport f := closure_mono incl
  have cF : HasCompactSupport F := hcf.of_isClosed_subset isClosed_closure incl'
  have a₁ : ∀ᵐ x ∂ℒ, a.1 x = (f-w) x := by
    filter_upwards [Lp.coeFn_sub (w_smooth_pair f hf hcf).1 (w_smooth_pair w hw hc).1,
      (smooth_test_l2 hf hcf).coeFn_toLp, (smooth_test_l2 hw hc).coeFn_toLp] with x h₁ h₂ h₃
    change ((w_smooth_pair f hf hcf).1 - (w_smooth_pair w hw hc).1) x = _
    rw [h₁]
    change (smooth_test_l2 hf hcf).toLp f x - (smooth_test_l2 hw hc).toLp w x = _
    rw [h₂,h₃]
    rfl
  have a₂ : ∀ᵐ x ∂ℒ, a.2 x = gradient (f-w) x := by
    filter_upwards [Lp.coeFn_sub (w_smooth_pair f hf hcf).2 (w_smooth_pair w hw hc).2,
      (smooth_gradient_l2 hf hcf).coeFn_toLp, (smooth_gradient_l2 hw hc).coeFn_toLp] with x h₁ h₂ h₃
    change ((w_smooth_pair f hf hcf).2 - (w_smooth_pair w hw hc).2) x = _
    rw [h₁]
    change (smooth_gradient_l2 hf hcf).toLp (gradient f) x -
      (smooth_gradient_l2 hw hc).toLp (gradient w) x = _
    rw [h₂,h₃]
    simp [gradient, fderiv_sub ((hf.differentiable (by simp)) x) ((hw.differentiable (by simp)) x)]
  refine ⟨F,hF,cF,incl'.trans hs,Prod.ext ?_ ?_⟩
  · apply Lp.ext
    filter_upwards [lip.coeFn_compLp p0 a.1, a₁, (smooth_test_l2 hF cF).coeFn_toLp] with x e q r
    change (lip.compLp p0 a.1) x = _
    rw [e,Function.comp_apply,q,r]
    rfl
  · apply Lp.ext
    filter_upwards [w_l2_smul_ae (fun x ↦ deriv p (a.1 x)) a.2
      ((hp.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable a.1))
      (Eventually.of_forall fun _ ↦ bd _), a₁,a₂,(smooth_gradient_l2 hF cF).coeFn_toLp] with x e q r z
    unfold w_comp_pair
    rw [e,q,r,z]
    exact (dirichlet_gradient_comp (hp.differentiable (by simp)) (hD.differentiable (by simp)) x).symm

theorem dirichlet_smooth_barrier_admissible {Ω : Set E} {p : ℝ → ℝ} {C : ℝ≥0}
    (hp : ContDiff ℝ ∞ p) (p0 : p 0 = 0) (lip : LipschitzWith C p)
    (bd : ∀ s, ‖deriv p s‖ ≤ C) (hsign : ∀ s ≤ 0, p s = 0)
    (w : E → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (w₀ : ∀ x, 0 ≤ w x) (a : zeroDirichletGraph Ω) :
    w_comp_pair hp p0 lip bd (a.val - w_smooth_pair w hw hc) ∈ zeroDirichletGraph Ω := by
  obtain ⟨s,hs,h⟩ := mem_closure_iff_seq_limit.mp (show
    a.val ∈ closure (smoothScalarGradientGraph Ω : Set (U × V)) from a.property)
  obtain ⟨k,_,hk⟩ := w_comp_pair_subseq hp p0 lip bd
    (h.sub (tendsto_const_nhds (x := w_smooth_pair w hw hc)))
  exact mem_closure_iff_seq_limit.mpr
    ⟨_, fun n ↦ w_comp_pair_smooth_offset hp p0 lip bd hsign w hw hc w₀ _ (hs (k n)), hk⟩

#print axioms dirichlet_smooth_barrier_admissible
end
end WassersteinHarmonicMapUniqueness
