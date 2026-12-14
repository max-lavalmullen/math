import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Weak compactness for a bounded sequence of kinetic Hilbert fields,
with strongly converging tests and converging right hand sides. No
sequential compactness or separability of the Hilbert space is assumed. -/
open Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem bounded_hilbert_fields_limit_tests {v : ℕ → H} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R)
    {a : ℕ → J → H} {b : ℕ → J → ℝ} {a₀ : J → H} {b₀ : J → ℝ}
    (ha : ∀ j, Tendsto (fun n ↦ a n j) atTop (𝓝 (a₀ j)))
    (hb : ∀ j, Tendsto (fun n ↦ b n j) atTop (𝓝 (b₀ j)))
    (he : ∀ n j, inner ℝ (v n) (a n j) = b n j) :
    ∃ w : H, ‖w‖ ≤ R ∧ ∀ j, inner ℝ w (a₀ j) = b₀ j := by
  let A := InnerProductSpace.toDual ℝ H
  let g (n : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual (A (v n))
  let K := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R
  have hK : IsCompact K := WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ H) R
  have hg (n : ℕ) : g n ∈ K := by
    change WeakDual.toStrongDual (g n) ∈ Metric.closedBall 0 R
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖A (v n)‖ ≤ R
    simpa only [A, LinearIsometryEquiv.norm_map] using hR n
  have gg : Filter.map g (atTop : Filter ℕ) ≤ 𝓟 K := by
    apply Filter.le_principal_iff.mpr
    change ∀ᶠ n in atTop, g n ∈ K
    exact Eventually.of_forall hg
  obtain ⟨h,hh,hcl⟩ := hK.exists_mapClusterPt gg
  let w := A.symm (WeakDual.toStrongDual h)
  refine ⟨w, ?_, ?_⟩
  · change WeakDual.toStrongDual h ∈ Metric.closedBall 0 R at hh
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    simpa only [w,LinearIsometryEquiv.norm_map] using hh
  · intro j
    let e (h : WeakDual ℝ H) := h (a₀ j)
    have ce : Continuous e := WeakBilin.eval_continuous _ _
    have normDiff : Tendsto (fun n ↦ ‖inner ℝ (v n) (a₀ j) - b₀ j‖) atTop (𝓝 0) := by
      have T1 : Tendsto (fun n ↦ R*‖a₀ j-a n j‖) atTop (𝓝 0) := by
        have aDiff := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ a₀ j) atTop (𝓝 (a₀ j))).sub (ha j)
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ R) atTop (𝓝 R)).mul aDiff.norm
        simpa only [sub_self,norm_zero,mul_zero] using h
      have T2 : Tendsto (fun n ↦ ‖b n j-b₀ j‖) atTop (𝓝 0) := by
        simpa only [sub_self,norm_zero] using ((hb j).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ b₀ j) atTop (𝓝 (b₀ j)))).norm
      have T := T1.add T2
      rw [add_zero] at T
      apply squeeze_zero (fun _ ↦ norm_nonneg _) _ T
      intro n
      have eq : inner ℝ (v n) (a₀ j) - b₀ j =
          inner ℝ (v n) (a₀ j-a n j) + (b n j-b₀ j) := by
        rw [inner_sub_right,he]
        ring
      rw [eq]
      exact (norm_add_le _ _).trans (add_le_add_right
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hR n) (norm_nonneg _))) _)
    have L : Tendsto (fun n ↦ e (g n)) atTop (𝓝 (b₀ j)) := by
      change Tendsto (fun n ↦ inner ℝ (v n) (a₀ j)) atTop (𝓝 (b₀ j))
      exact (tendsto_iff_norm_sub_tendsto_zero).mpr normDiff
    have cr : ClusterPt h (Filter.map g atTop) := hcl
    let F := 𝓝 h ⊓ Filter.map g atTop
    letI : NeBot F := cr
    have t1 : Tendsto e F (𝓝 (e h)) := ce.continuousAt.mono_left inf_le_left
    have t2 : Tendsto e F (𝓝 (b₀ j)) := by
      apply Tendsto.mono_left _ inf_le_right
      change Filter.map e (Filter.map g atTop) ≤ _
      rw [Filter.map_map]
      exact L
    have hEq := tendsto_nhds_unique t1 t2
    change inner ℝ (A.symm (WeakDual.toStrongDual h)) (a₀ j) = b₀ j
    rw [InnerProductSpace.toDual_symm_apply]
    exact hEq

#print axioms bounded_hilbert_fields_limit_tests
end
end WassersteinHarmonicMapUniqueness
