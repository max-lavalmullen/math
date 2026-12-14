import MathProofs.WassersteinJointSobolevDensity
import MathProofs.WassersteinSobolevCutoff
import MathProofs.WassersteinL2VectorMultiplier

/-! Cutoffs approximate the joint ambient graph without imposing
compact support on the original weak state. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem globalWeakGradient_smooth_cutoff {Ω : Set E} {f χ : E → ℝ} {G : E → E}
    (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ)
    (h : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hΩ : tsupport χ ⊆ Ω) :
    globalWeakGradient (fun x ↦ χ x*f x)
      (fun x ↦ χ x • G x + f x • gradient χ x) := by
  intro z
  have mg : MemLp (directionGrad G z) 2 ℒ := by
    let L : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) z
    have e : (fun x ↦ L (G x)) = directionGrad G z := by
      funext x
      exact InnerProductSpace.toDual_apply.trans (real_inner_comm _ _)
    rw [← e]
    exact L.comp_memLp' mG
  have H := weakDirectionalDerivative_smooth_cutoff
    (mf.locallyIntegrable (by norm_num)) (mg.locallyIntegrable (by norm_num)) (h z) hχ hc hΩ
  have eq : directionGrad (fun x ↦ χ x • G x + f x • gradient χ x) z =
      (fun x ↦ χ x * directionGrad G z x + fderiv ℝ χ x z * f x) := by
    funext x
    simp only [directionGrad,inner_add_left,real_inner_smul_left,gradient_inner_eq_fderiv]
    ring
  rw [eq]
  exact H

theorem ambient_graph_mem_of_cutoff_exhaustion {f : E → ℝ} {G : E → E}
    (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ) (h : globalWeakGradient f G)
    (χ : ℕ → E → ℝ) (sm : ∀ n, ContDiff ℝ ∞ (χ n)) (cp : ∀ n, HasCompactSupport (χ n))
    (rng : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) {C : ℝ}
    (bnd : ∀ n x, ‖gradient (χ n) x‖ ≤ C)
    (lim : ∀ x, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    (glim : ∀ x, Tendsto (fun n ↦ gradient (χ n) x) atTop (𝓝 0)) :
    (mf.toLp f,mG.toLp G) ∈ zeroDirichletGraph (Set.univ : Set E) := by
  let m (n : ℕ) : AEStronglyMeasurable (χ n) ℒ := (sm n).continuous.aestronglyMeasurable
  let r (n : ℕ) : ∀ᵐ x ∂ℒ, 0 ≤ χ n x ∧ χ n x ≤ 1 := Eventually.of_forall (rng n)
  let z (n : ℕ) : ∀ᵐ x ∂ℒ, ‖χ n x‖ ≤ 1 := (r n).mono (fun _ h ↦ by
    rw [Real.norm_of_nonneg h.1]; exact h.2)
  let af (n : ℕ) := w_l2_smul_mem (m n) mf (z n)
  let aG (n : ℕ) := w_l2_smul_mem (m n) mG (z n)
  let gm (n : ℕ) : AEStronglyMeasurable (gradient (χ n)) ℒ :=
    (gradient_contDiff_supported (sm n) (cp n)).1.aestronglyMeasurable
  let gb (n : ℕ) : ∀ᵐ x ∂ℒ, ‖gradient (χ n) x‖ ≤ C := Eventually.of_forall (bnd n)
  let aD (n : ℕ) := w_l2_vector_multiplier_mem (gm n) mf (gb n)
  let a (n : ℕ) : U × V :=
    ((af n).toLp (fun x ↦ χ n x • f x),
      (aG n).toLp (fun x ↦ χ n x • G x) + (aD n).toLp (fun x ↦ f x • gradient (χ n) x))
  have ha (n : ℕ) : a n ∈ zeroDirichletGraph (Set.univ : Set E) := by
    have H := ambient_graph_mem_of_compact_global_weak (af n) ((aG n).add (aD n))
      ((cp n).mul_right)
      (globalWeakGradient_smooth_cutoff mf mG h (sm n) (cp n) (subset_univ _))
    change ((af n).toLp _,(aG n).toLp _+(aD n).toLp _) ∈ _
    rw [← MemLp.toLp_add]
    exact H
  have fl := w_l2_multiplier_tendsto_one m mf r (Eventually.of_forall lim)
  have gl := w_l2_multiplier_tendsto_one m mG r (Eventually.of_forall lim)
  have dl := w_l2_vector_multiplier_tendsto_zero gm mf gb (Eventually.of_forall glim)
  have L : Tendsto a atTop (𝓝 (mf.toLp f,mG.toLp G)) := by
    simpa only [add_zero] using fl.prodMk_nhds (gl.add dl)
  exact (zeroDirichletGraph_closed (Set.univ : Set E)).mem_of_tendsto L
    (Eventually.of_forall ha)

#print axioms globalWeakGradient_smooth_cutoff
#print axioms ambient_graph_mem_of_cutoff_exhaustion
end
end WassersteinHarmonicMapUniqueness
