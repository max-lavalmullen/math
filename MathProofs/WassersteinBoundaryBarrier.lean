import MathProofs.WassersteinDirichletBarrierComparison
/-! Admissibility and comparison for a barrier that may change sign on a closed set strictly inside the source. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)
theorem w_comp_pair_smooth_boundary_offset {Ω : Set E} {p : ℝ → ℝ} {C : ℝ≥0}
    (hp : ContDiff ℝ ∞ p) (p0 : p 0 = 0) (lip : LipschitzWith C p)
    (bd : ∀ s, ‖deriv p s‖ ≤ C) (hsign : ∀ s ≤ 0, p s = 0)
    (w : E → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {S : Set E} (sclosed : IsClosed S) (sinside : S ⊆ Ω) (w₀ : ∀ x ∉ S, 0 ≤ w x) (a : U × V) (ha : a ∈ smoothScalarGradientGraph Ω) :
    w_comp_pair hp p0 lip bd (a - w_smooth_pair w hw hc) ∈ smoothScalarGradientGraph Ω := by
  obtain ⟨f,hf,hcf,hs,rfl⟩ := ha
  let a := w_smooth_pair f hf hcf - w_smooth_pair w hw hc
  change w_comp_pair hp p0 lip bd a ∈ _
  let F := p ∘ (f-w)
  have hD : ContDiff ℝ ∞ (f-w) := hf.sub hw
  have hF : ContDiff ℝ ∞ F := hp.comp hD
  have incl : Function.support F ⊆ tsupport f ∪ S := by
    intro x hx
    by_contra h
    have z : f x = 0 := by
      by_contra hn
      exact h (Or.inl (subset_tsupport _ hn))
    exact hx (hsign _ (by change f x - w x ≤ 0; rw [z]; linarith [w₀ x (fun u ↦ h (Or.inr u))]))
  have incl' : tsupport F ⊆ tsupport f ∪ S :=
    closure_minimal incl (isClosed_closure.union sclosed)
  have cF : HasCompactSupport F := (hcf.sub hc).comp_left p0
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
  refine ⟨F,hF,cF,incl'.trans (union_subset hs sinside),Prod.ext ?_ ?_⟩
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

theorem dirichlet_smooth_boundary_barrier_admissible {Ω : Set E} {p : ℝ → ℝ} {C : ℝ≥0}
    (hp : ContDiff ℝ ∞ p) (p0 : p 0 = 0) (lip : LipschitzWith C p)
    (bd : ∀ s, ‖deriv p s‖ ≤ C) (hsign : ∀ s ≤ 0, p s = 0)
    (w : E → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {S : Set E} (sclosed : IsClosed S) (sinside : S ⊆ Ω) (w₀ : ∀ x ∉ S, 0 ≤ w x) (a : zeroDirichletGraph Ω) :
    w_comp_pair hp p0 lip bd (a.val - w_smooth_pair w hw hc) ∈ zeroDirichletGraph Ω := by
  obtain ⟨s,hs,h⟩ := mem_closure_iff_seq_limit.mp (show
    a.val ∈ closure (smoothScalarGradientGraph Ω : Set (U × V)) from a.property)
  obtain ⟨k,_,hk⟩ := w_comp_pair_subseq hp p0 lip bd
    (h.sub (tendsto_const_nhds (x := w_smooth_pair w hw hc)))
  exact mem_closure_iff_seq_limit.mpr
    ⟨_, fun n ↦ w_comp_pair_smooth_boundary_offset hp p0 lip bd hsign w hw hc sclosed sinside w₀ _ (hs (k n)), hk⟩

theorem dirichlet_smooth_boundary_barrier_comparison {Ω : Set E} {R : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    (a : zeroDirichletGraph Ω)
    (w : E → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {S : Set E} (sclosed : IsClosed S) (sinside : S ⊆ Ω) (w₀ : ∀ x ∉ S, 0 ≤ w x)
    (hsub : ∀ b : zeroDirichletGraph Ω, (∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) →
      (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) ≤
      ∫ x : E, inner ℝ (gradient w x) (b.val.2 x)) :
    ∀ᵐ x ∂ℒ, a.val.1 x ≤ w x := by
  let v := w_smooth_pair w hw hc
  let g := a.val-v
  have hdg := dirichlet_smooth_boundary_barrier_admissible (Ω := Ω) (w_positive_detector_contDiff 0)
    (w_positive_detector_zero (K := 0) le_rfl le_rfl) (w_positive_detector_lip 0)
    (fun s ↦ (w_positive_detector_deriv_bounds 0 s).2)
    (fun s hs ↦ w_positive_detector_zero le_rfl hs) w hw hc sclosed sinside w₀ a
  have vg : ∀ᵐ x ∂ℒ, v.2 x = gradient w x := (smooth_gradient_l2 hw hc).coeFn_toLp
  have vz : ∀ᵐ x ∂ℒ, v.1 x = w x := (smooth_test_l2 hw hc).coeFn_toLp
  have hg : ∀ b : zeroDirichletGraph Ω, (∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) →
        (∫ x : E, inner ℝ (g.2 x) (b.val.2 x)) ≤ 0 := by
    intro b hb
    rw [← L2.inner_def]
    change inner ℝ (a.val.2 - v.2) b.val.2 ≤ 0
    rw [inner_sub_left, L2.inner_def, L2.inner_def, sub_nonpos]
    have ve : (∫ x : E, inner ℝ (v.2 x) (b.val.2 x)) =
        ∫ x : E, inner ℝ (gradient w x) (b.val.2 x) :=
      integral_congr_ae (vg.mono fun x hx ↦ congrArg (fun u ↦ inner ℝ u (b.val.2 x)) hx)
    rw [ve]
    exact hsub b hb
  have q := dirichlet_test_pair_upper hR hΩ hd (K := 0) le_rfl g hdg hg
  change ∀ᵐ x ∂ℒ, (a.val.1-v.1) x ≤ 0 at q
  filter_upwards [q,Lp.coeFn_sub a.val.1 v.1,vz] with x h e f
  rw [e] at h
  change a.val.1 x - v.1 x ≤ 0 at h
  rw [f] at h
  exact sub_nonpos.mp h


#print axioms w_comp_pair_smooth_boundary_offset
#print axioms dirichlet_smooth_boundary_barrier_admissible
#print axioms dirichlet_smooth_boundary_barrier_comparison
end
end WassersteinHarmonicMapUniqueness
