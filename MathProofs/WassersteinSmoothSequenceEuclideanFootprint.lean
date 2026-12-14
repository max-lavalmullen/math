import MathProofs.WassersteinMovingPhysicalCapGeometry
import MathProofs.WassersteinUniformSlopeSmoothExtension

/-! Reparametrize the coordinate mollifications on the actual Euclidean
horizontal base. Extend them only after recentering, retaining a
uniform first-slope bound and the original pointwise graph limit. -/
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "J" => (Fin d → ℝ)
local notation "E" => SourceEuclidean (d+1)

def euclideanGraphExtensionSlope (d : ℕ) (L : ℝ≥0) : ℝ≥0 :=
  ⟨Classical.choose (uniform_slope_smooth_graph_extension (d:=d))*(L:ℝ),
    mul_nonneg (Classical.choose_spec (uniform_slope_smooth_graph_extension (d:=d))).1.le L.coe_nonneg⟩

set_option maxHeartbeats 1600000 in
theorem smooth_sequence_euclidean_footprint
    (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
    {b : ℕ → J → ℝ} {g : J → ℝ} {L : ℝ≥0}
    (bs : ∀ n, ContDiff ℝ ∞ (b n)) (bl : ∀ n, LipschitzWith L (b n))
    (bt : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 (g x)))
    (x₀ : X) {ρ : ℝ} (ρ0 : 0 < ρ) :
    let L' := euclideanGraphExtensionSlope d L
    ∃ (h : ℕ → X → ℝ) (M : ℕ → ℝ≥0),
      (∀ n, ContDiff ℝ ∞ (h n) ∧ LipschitzWith L' (h n) ∧ LipschitzWith (M n) (fderiv ℝ (h n))) ∧
      (∀ n, EqOn (h n) (b n ∘ (WithLp.ofLp : X → J)) (closedBall x₀ ρ)) ∧
      ∀ x ∈ closedBall x₀ ρ, Tendsto (fun n => rigidRellichGraph i T a (h n) x) atTop
        (𝓝 (rigidRellichGraph i T a (g ∘ (WithLp.ofLp : X → J)) x)) := by
  let L' := euclideanGraphExtensionSlope d L
  let A := PiLp.continuousLinearEquiv 2 ℝ (β:=fun _ : Fin d => ℝ)
  have Xs (n : ℕ) : ContDiff ℝ ∞ (b n ∘ (WithLp.ofLp : X → J)) := (bs n).comp A.contDiff
  have Xl (n : ℕ) : LipschitzWith L (b n ∘ (WithLp.ofLp : X → J)) := by
    simpa only [mul_one] using (bl n).comp (coordOfLp_one_lipschitz (d:=d))
  have ext (n : ℕ) := (Classical.choose_spec (uniform_slope_smooth_graph_extension (d:=d))).2 (Xs n) (Xl n) x₀ ρ0
  choose h hs he hd M hm using ext
  have hl (n : ℕ) : LipschitzWith L' (h n) :=
    lipschitzWith_of_nnnorm_fderiv_le ((hs n).differentiable (by simp)) (hd n)
  refine ⟨h,M,fun n => ⟨hs n,hl n,hm n⟩,he,?_⟩
  intro x hx
  have U : Tendsto (fun n => h n x) atTop (𝓝 (g (WithLp.ofLp x))) :=
    (bt (WithLp.ofLp x)).congr (fun n => (he n hx).symm)
  let B (t : ℝ) : E := sobRigidHomeomorph T a (rellichVerticalSplit i (x,t))
  have Bc : Continuous B := (sobRigidHomeomorph T a).continuous.comp
    ((rellichVerticalSplit i).continuous.comp (continuous_const.prodMk continuous_id))
  exact Bc.continuousAt.tendsto.comp U

#print axioms smooth_sequence_euclidean_footprint
end
end WassersteinHarmonicMapUniqueness
