import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinVariableMultiplierLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Sequences

/-! The smooth scalar chain rule on the actual closed Sobolev graph. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem smooth_gradient_comp_scalar {q : ℝ → ℝ} {f : E → ℝ}
    (hq : Differentiable ℝ q) (hf : Differentiable ℝ f) (x : E) :
    gradient (q ∘ f) x = deriv q (f x) • gradient f x := by
  have D := (hq (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt
  rw [gradient,D.fderiv, map_smul]
  rfl

def smoothGraphPair {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : U × V :=
  ((smooth_test_l2 hf hc).toLp f, (smooth_gradient_l2 hf hc).toLp (gradient f))

def composedScalarGraph {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {D : ℝ≥0}
    (lip : LipschitzWith D q) (h0 : q 0 = 0) (bq : ∀ t, ‖deriv q t‖ ≤ D)
    (a : U × V) : U × V :=
  (lip.compLp h0 a.1, boundedMultiplier (hq.continuous_deriv (by simp)) bq a.1 a.2)

theorem composedScalarGraph_tendsto {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {D : ℝ≥0}
    (lip : LipschitzWith D q) (h0 : q 0 = 0) (bq : ∀ t, ‖deriv q t‖ ≤ D)
    {a : ℕ → U × V} {w : U × V} (lim : Tendsto a atTop (𝓝 w)) :
    Tendsto (fun n ↦ composedScalarGraph hq lip h0 bq (a n)) atTop
      (𝓝 (composedScalarGraph hq lip h0 bq w)) := by
  have H₁ := continuous_fst.continuousAt.tendsto.comp lim
  have H₂ := continuous_snd.continuousAt.tendsto.comp lim
  exact ((lip.continuous_compLp h0).continuousAt.tendsto.comp H₁).prodMk_nhds
    (boundedMultiplier_joint_tendsto (hq.continuous_deriv (by simp)) bq H₁ H₂)

theorem composedScalarGraph_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {D : ℝ≥0}
    (lip : LipschitzWith D q) (h0 : q 0 = 0) (bq : ∀ t, ‖deriv q t‖ ≤ D)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    composedScalarGraph hq lip h0 bq (smoothGraphPair hf hc) =
      smoothGraphPair (hq.comp hf) (hc.comp_left h0) := by
  apply Prod.ext
  · apply Lp.ext
    let u := (smooth_test_l2 hf hc).toLp f
    have h₁ := lip.coeFn_compLp h0 u
    have h₂ := (smooth_test_l2 hf hc).coeFn_toLp
    have h₃ := (smooth_test_l2 (hq.comp hf) (hc.comp_left h0)).coeFn_toLp
    filter_upwards [h₁,h₂,h₃] with x hx hh hk
    change (lip.compLp h0 u) x =
      (smooth_test_l2 (hq.comp hf) (hc.comp_left h0)).toLp (q ∘ f) x
    change u x = f x at hh
    rw [hx,hk]
    exact congrArg q hh
  · apply Lp.ext
    let u := (smooth_test_l2 hf hc).toLp f
    let g := (smooth_gradient_l2 hf hc).toLp (gradient f)
    let cq := hq.continuous_deriv (by simp)
    have h₁ := (boundedMultiplier_memLp cq bq u g).coeFn_toLp
    have h₂ := (smooth_test_l2 hf hc).coeFn_toLp
    have h₃ := (smooth_gradient_l2 hf hc).coeFn_toLp
    have h₄ := (smooth_gradient_l2 (hq.comp hf) (hc.comp_left h0)).coeFn_toLp
    filter_upwards [h₁,h₂,h₃,h₄] with x hx hh hg hk
    change boundedMultiplier cq bq u g x =
      (smooth_gradient_l2 (hq.comp hf) (hc.comp_left h0)).toLp (gradient (q ∘ f)) x
    change u x = f x at hh
    change g x = gradient f x at hg
    change boundedMultiplier cq bq u g x = _ at hx
    rw [hx,hk,smooth_gradient_comp_scalar (hq.differentiable (by simp))
      (hf.differentiable (by simp)),hh,hg]

theorem smooth_graph_compact_sequence {Ω : Set E} (u : zeroDirichletGraph Ω) :
    ∃ (f : ℕ → E → ℝ) (hs : ∀ n, ContDiff ℝ ∞ (f n))
      (hc : ∀ n, HasCompactSupport (f n)),
      (∀ n, tsupport (f n) ⊆ Ω) ∧
      Tendsto (fun n ↦ smoothGraphPair (hs n) (hc n)) atTop (𝓝 u.val) := by
  have h : u.val ∈ closure (smoothScalarGradientGraph Ω : Set (U × V)) := u.property
  obtain ⟨a,ha,L⟩ := mem_closure_iff_seq_limit.mp h
  choose f fs fc fsub fa using fun n => show ∃ (f : E → ℝ) (fs : ContDiff ℝ ∞ f)
      (fc : HasCompactSupport f), tsupport f ⊆ Ω ∧ a n = smoothGraphPair fs fc from ha n
  exact ⟨f,fs,fc,fsub,L.congr fa⟩

theorem composedScalarGraph_sequence {Ω : Set E} (u : zeroDirichletGraph Ω)
    {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {D : ℝ≥0} (lip : LipschitzWith D q)
    (h0 : q 0 = 0) (bq : ∀ t, ‖deriv q t‖ ≤ D) {B : ℝ} (range : ∀ t, ‖q t‖ ≤ B) :
    ∃ (w : zeroDirichletGraph Ω) (f : ℕ → E → ℝ)
      (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n)),
      w.val = composedScalarGraph hq lip h0 bq u.val ∧
      (∀ n, tsupport (f n) ⊆ Ω) ∧ (∀ n x, ‖f n x‖ ≤ B) ∧
      Tendsto (fun n ↦ smoothGraphPair (hs n) (hc n)) atTop (𝓝 w.val) := by
  obtain ⟨g,gs,gc,gsub,L⟩ := smooth_graph_compact_sequence u
  let f (n : ℕ) := q ∘ g n
  have fs (n : ℕ) : ContDiff ℝ ∞ (f n) := hq.comp (gs n)
  have fc (n : ℕ) : HasCompactSupport (f n) := (gc n).comp_left h0
  have sb (n : ℕ) : tsupport (f n) ⊆ Ω :=
    (closure_mono (Function.support_comp_subset h0 (g n))).trans (gsub n)
  have LL := (composedScalarGraph_tendsto hq lip h0 bq L).congr
    (fun n ↦ composedScalarGraph_smooth hq lip h0 bq (gs n) (gc n))
  have ht : composedScalarGraph hq lip h0 bq u.val ∈ zeroDirichletGraph Ω := by
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n ↦ smoothGraphPair (fs n) (fc n), ?_, LL⟩
    exact fun n ↦ ⟨f n, fs n, fc n, sb n, rfl⟩
  exact ⟨⟨_,ht⟩,f,fs,fc,rfl,sb,fun _ _ ↦ range _,LL⟩

#print axioms smooth_gradient_comp_scalar
#print axioms composedScalarGraph_tendsto
#print axioms composedScalarGraph_smooth
#print axioms smooth_graph_compact_sequence
#print axioms composedScalarGraph_sequence
end
end WassersteinHarmonicMapUniqueness
