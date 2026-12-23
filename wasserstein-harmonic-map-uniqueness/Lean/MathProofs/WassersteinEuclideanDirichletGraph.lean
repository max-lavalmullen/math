import MathProofs.WassersteinDirichletPoincare
import MathProofs.WassersteinScalarDirichletVariational
import MathProofs.WassersteinUnitBallIsotropy
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Concrete closure of smooth compactly supported scalar functions
and their Euclidean gradients. The regularity needed here is only
boundedness of the source. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem gradient_inner_eq_fderiv (f : E → ℝ) (x z : E) :
    inner ℝ (gradient f x) z = fderiv ℝ f x z :=
  InnerProductSpace.toDual_symm_apply

theorem gradient_contDiff_supported {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (gradient f) ∧ HasCompactSupport (gradient f) := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by simp)), ?_⟩
  exact (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)

theorem smooth_test_l2 {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : MemLp f 2 ℒ :=
  hf.continuous.memLp_of_hasCompactSupport hc

theorem smooth_gradient_l2 {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : MemLp (gradient f) 2 ℒ :=
  (gradient_contDiff_supported hf hc).1.memLp_of_hasCompactSupport (gradient_contDiff_supported hf hc).2

def smoothScalarGradientGraph (Ω : Set E) : Submodule ℝ (U × V) where
  carrier := {a | ∃ (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
    tsupport f ⊆ Ω ∧ a = ((smooth_test_l2 hf hc).toLp f, (smooth_gradient_l2 hf hc).toLp (gradient f))}
  zero_mem' := by
    have hg : gradient (0 : E → ℝ) = (0 : E → E) := by
      ext x
      simp [gradient, fderiv_const]
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport], ?_⟩
    apply Prod.ext
    · exact (MemLp.toLp_zero (smooth_test_l2 (f:=0) contDiff_const HasCompactSupport.zero)).symm
    · have EE : ((smooth_gradient_l2 (f:=0) contDiff_const HasCompactSupport.zero).toLp
        (gradient (0 : E → ℝ))) = 0 :=
          ((smooth_gradient_l2 (f:=0) contDiff_const HasCompactSupport.zero).toLp_congr
            MemLp.zero (Eventually.of_forall fun x ↦ congrFun hg x)).trans (MemLp.toLp_zero _)
      exact EE.symm
  add_mem' := by
    rintro a b ⟨f,hf,hcf,hsf,rfl⟩ ⟨g,hg,hcg,hsg,rfl⟩
    have e (x : E) : gradient (f+g) x = (gradient f + gradient g) x := by
      unfold gradient
      rw [fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
      simp
    refine ⟨f+g,hf.add hg,hcf.add hcg,tsupport_add.subset.trans (union_subset hsf hsg),?_⟩
    apply Prod.ext
    · exact ((smooth_test_l2 hf hcf).toLp_add (smooth_test_l2 hg hcg)).symm
    · simp only [Prod.snd_add]
      rw [← (smooth_gradient_l2 hf hcf).toLp_add (smooth_gradient_l2 hg hcg)]
      exact ((smooth_gradient_l2 (hf.add hg) (hcf.add hcg)).toLp_congr
        ((smooth_gradient_l2 hf hcf).add (smooth_gradient_l2 hg hcg)) (Eventually.of_forall e)).symm
  smul_mem' := by
    rintro c a ⟨f,hf,hcf,hsf,rfl⟩
    have hs : ContDiff ℝ ∞ (c • f) := hf.const_smul c
    have hc : HasCompactSupport (c • f) := hcf.smul_left (f := fun _ ↦ c)
    have e (x : E) : gradient (c • f) x = (c • gradient f) x := by
      unfold gradient
      rw [fderiv_const_smul ((hf.differentiable (by simp)) x)]
      simp
    refine ⟨c•f,hs,hc,?_,?_⟩
    · exact (tsupport_smul_subset_right (fun _ : E ↦ c) f).trans hsf
    · apply Prod.ext
      · exact ((smooth_test_l2 hf hcf).toLp_const_smul c).symm
      · change c • (smooth_gradient_l2 hf hcf).toLp (gradient f) =
          (smooth_gradient_l2 hs hc).toLp (gradient (c • f))
        rw [← (smooth_gradient_l2 hf hcf).toLp_const_smul c]
        exact ((smooth_gradient_l2 hs hc).toLp_congr
          ((smooth_gradient_l2 hf hcf).const_smul c) (Eventually.of_forall e)).symm

def zeroDirichletGraph (Ω : Set E) : Submodule ℝ (U × V) :=
  (smoothScalarGradientGraph Ω).topologicalClosure

theorem zeroDirichletGraph_closed (Ω : Set E) : IsClosed (zeroDirichletGraph Ω : Set (U × V)) :=
  (smoothScalarGradientGraph Ω).isClosed_topologicalClosure

theorem smooth_graph_poincare {Ω : Set E} {R : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {a : U × V} (ha : a ∈ smoothScalarGradientGraph Ω) :
    ‖a.1‖ ≤ (2*R+1)*‖a.2‖ := by
  obtain ⟨f,hf,hc,hs,rfl⟩ := ha
  let z : E := EuclideanSpace.single ⟨0,hd⟩ 1
  have hz : ‖z‖ = 1 := by simp [z, EuclideanSpace.norm_single]
  have hf₀ : ∀ x, R < ‖x‖ → f x = 0 := by
    intro x hx
    by_contra h
    have hh : x ∈ Metric.closedBall (0 : E) R := hΩ (hs (subset_tsupport _ h))
    exact (not_le_of_gt hx) (by simpa [Metric.mem_closedBall] using hh)
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg : MemLp (fun x ↦ fderiv ℝ f x z) 2 ℒ :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ z)
  have b := scalar_poincare_long_translation hR (show 2*R < 2*R+1 by linarith) hf' hf₀ z hz
    (smooth_test_l2 hf hc) hg
  refine b.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [Lp.norm_toLp, Lp.norm_toLp]
  apply ENNReal.toReal_mono (smooth_gradient_l2 hf hc).eLpNorm_ne_top
  apply eLpNorm_mono_ae
  exact Eventually.of_forall fun x ↦ by
    rw [← gradient_inner_eq_fderiv]
    simpa [hz] using (norm_inner_le_norm (𝕜 := ℝ) (gradient f x) z)

theorem zeroDirichletGraph_poincare {Ω : Set E} {R : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    (a : zeroDirichletGraph Ω) : ‖a.val.1‖ ≤ (2*R+1)*‖a.val.2‖ := by
  have he : IsClosed {x : U × V | ‖x.1‖ ≤ (2*R+1)*‖x.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  have inc : (smoothScalarGradientGraph Ω : Set (U × V)) ⊆
      {x : U × V | ‖x.1‖ ≤ (2*R+1)*‖x.2‖} :=
    fun _ h ↦ smooth_graph_poincare hR hΩ hd h
  exact closure_minimal inc he a.property

#print axioms zeroDirichletGraph_poincare
end
end WassersteinHarmonicMapUniqueness
