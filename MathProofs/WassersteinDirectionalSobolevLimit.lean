import MathProofs.WassersteinDirectionalL2Limit
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Passage to the graph closure of the derivative. No claim here that the
Lipschitz-domain Sobolev extension and its density theorem are formalized. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [SigmaFinite μ] [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] [μ.IsAddRightInvariant]

theorem scalarDQLp_sub (t : ℝ) (z : E) (F H : Lp ℝ 2 μ) :
    scalarDQLp t z (F-H) = scalarDQLp t z F - scalarDQLp t z H := by
  simp only [scalarDQLp, map_sub, ← smul_sub]
  exact congrArg (fun x : Lp ℝ 2 μ ↦ t⁻¹ • x) (by abel)

theorem continuous_scalarDQLp (t : ℝ) (z : E) :
    Continuous (scalarDQLp (μ := μ) t z) := by
  have hi : Isometry (directionalTranslate (t • z) : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
    Lp.isometry_compMeasurePreserving (measurePreserving_add_right μ (t • z))
  exact (hi.continuous.sub continuous_id).const_smul t⁻¹

theorem scalarDQLp_bound_of_graph_approximation
    (z : E) (F G : Lp ℝ 2 μ) (f : ℕ → E → ℝ)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (mf : ∀ n, MemLp (f n) 2 μ)
    (mg : ∀ n, MemLp (fun x ↦ fderiv ℝ (f n) x z) 2 μ)
    (hF : Tendsto (fun n ↦ (mf n).toLp (f n)) atTop (𝓝 F))
    (hG : Tendsto (fun n ↦ (mg n).toLp (fun x ↦ fderiv ℝ (f n) x z)) atTop (𝓝 G))
    (t : ℝ) (ht : t ≠ 0) : ‖scalarDQLp t z F‖ ≤ ‖G‖ :=
  le_of_tendsto_of_tendsto (((continuous_scalarDQLp t z).tendsto F).comp hF).norm hG.norm
    (Eventually.of_forall fun n ↦ scalarDQLp_smooth_bound (hf n) (mf n) z (mg n) t ht)

theorem scalarDQLp_of_graph_approximation
    (z : E) (F G : Lp ℝ 2 μ) (f : ℕ → E → ℝ)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (mf : ∀ n, MemLp (f n) 2 μ)
    (mg : ∀ n, MemLp (fun x ↦ fderiv ℝ (f n) x z) 2 μ)
    (hF : Tendsto (fun n ↦ (mf n).toLp (f n)) atTop (𝓝 F))
    (hG : Tendsto (fun n ↦ (mg n).toLp (fun x ↦ fderiv ℝ (f n) x z)) atTop (𝓝 G)) :
    Tendsto (fun t : ℝ ↦ scalarDQLp t z F) (𝓝[≠] 0) (𝓝 G) := by
  let Fn n := (mf n).toLp (f n)
  let Gn n := (mg n).toLp (fun x ↦ fderiv ℝ (f n) x z)
  have hdiff (t : ℝ) (ht : t ≠ 0) (n k : ℕ) :
      ‖scalarDQLp t z (Fn n - Fn k)‖ ≤ ‖Gn n - Gn k‖ := by
    have H (x : E) : fderiv ℝ (f n - f k) x z = fderiv ℝ (f n) x z - fderiv ℝ (f k) x z := by
      rw [fderiv_sub ((hf n).differentiable (by simp) x) ((hf k).differentiable (by simp) x)]
      rfl
    have E : (fun x ↦ fderiv ℝ (f n - f k) x z) =
      (fun x ↦ fderiv ℝ (f n) x z) - (fun x ↦ fderiv ℝ (f k) x z) := funext H
    have m : MemLp (fun x ↦ fderiv ℝ (f n - f k) x z) 2 μ := E ▸ (mg n).sub (mg k)
    have A : ((mf n).sub (mf k)).toLp _ = Fn n - Fn k := (mf n).toLp_sub (mf k)
    have B : m.toLp _ = Gn n - Gn k := by
      rw [← (mg n).toLp_sub (mg k)]
      exact m.toLp_congr ((mg n).sub (mg k)) (Eventually.of_forall H)
    rw [← A, ← B]
    exact scalarDQLp_smooth_bound (f := f n - f k) ((hf n).sub (hf k)) ((mf n).sub (mf k)) z m t ht
  have hdist (t : ℝ) (ht : t ≠ 0) (k : ℕ) :
      ‖scalarDQLp t z (F - Fn k)‖ ≤ ‖G - Gn k‖ := by
    have ha := (((continuous_scalarDQLp t z).tendsto (F - Fn k)).comp
      (hF.sub (tendsto_const_nhds (x := Fn k)))).norm
    have hb := (hG.sub (tendsto_const_nhds (x := Gn k))).norm
    exact le_of_tendsto_of_tendsto ha hb (Eventually.of_forall fun n ↦ hdiff t ht n k)
  rw [Metric.tendsto_nhds] at hG ⊢
  intro ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hG (ε/3) (by positivity))
  have hk' : ‖G - Gn k‖ < ε/3 := by
    rw [norm_sub_rev]
    exact (show dist (Gn k) G < ε/3 from hk k le_rfl)
  have hh := scalarDQLp_smooth_strong (hf k) (mf k) z (mg k)
  rw [Metric.tendsto_nhds] at hh
  have h0 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [h0, hh (ε/3) (by positivity)] with t ht hb
  rw [dist_eq_norm] at hb ⊢
  have ra : scalarDQLp t z F - G =
      (scalarDQLp t z F - scalarDQLp t z (Fn k)) +
      (scalarDQLp t z (Fn k) - Gn k) + (Gn k - G) := by abel
  have hc : ‖scalarDQLp t z F - scalarDQLp t z (Fn k)‖ ≤ ‖G - Gn k‖ := by
    rw [← scalarDQLp_sub]
    exact hdist t ht k
  have zb : ‖Gn k - G‖ < ε/3 := by rwa [norm_sub_rev]
  rw [ra]
  calc
    _ ≤ ‖scalarDQLp t z F - scalarDQLp t z (Fn k)‖ +
        ‖scalarDQLp t z (Fn k) - Gn k‖ + ‖Gn k - G‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ < ε := by linarith

#print axioms scalarDQLp_bound_of_graph_approximation
#print axioms scalarDQLp_of_graph_approximation
end
end WassersteinHarmonicMapUniqueness
