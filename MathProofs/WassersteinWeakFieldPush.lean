import MathProofs.WassersteinL2Pushforward
import MathProofs.WassersteinWeakHilbertField

/-! Adjoint conditioning transfers the actual coordinate weak pairing to
the pushforward phase law. -/
open MeasureTheory Filter Set
open scoped ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem velocityPushforward_pairing_test
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {S : A → B} (hS : MeasurePreserving S μ ν)
    {g : B → ℝ} (hg : MemLp g 2 ν) {v : A → ℝ} (hv : MemLp v 2 μ) :
    (∫ z, g z * velocityPushforward hS (hv.toLp v) z ∂ν) =
      ∫ x, g (S x) * v x ∂μ := by
  calc
    _ = ∫ z, hg.toLp g z * velocityPushforward hS (hv.toLp v) z ∂ν := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with z hz
      rw [hz]
    _ = ∫ x, hg.toLp g (S x) * hv.toLp v x ∂μ :=
      velocityPushforward_pairing hS (hg.toLp g) (hv.toLp v)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp,
        hv.coeFn_toLp] with x hgx hvx
      change hg.toLp g (S x) = g (S x) at hgx
      rw [hgx,hvx]

theorem weak_directional_push
    {A : Type*} [MeasurableSpace A] {d q : ℕ} {μ : Measure A}
    {ν : Measure (Phase d q)} [IsFiniteMeasure ν] {S : A → Phase d q}
    (hS : MeasurePreserving S μ ν) {W : A → Coord q}
    (hW : ∀ j : Fin q, MemLp (fun z ↦ W z j) 2 μ) (i : Fin d)
    {ψ : Phase d q → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    let F (z : Phase d q) (j : Fin q) :=
      velocityPushforward hS ((hW j).toLp fun x ↦ W x j) z
    (∫ z, fderiv ℝ ψ z (Pi.single i 1,0) + fderiv ℝ ψ z (0,F z) ∂ν) =
      ∫ x, fderiv ℝ ψ (S x) (Pi.single i 1,0) + fderiv ℝ ψ (S x) (0,W x) ∂μ := by
  let F (z : Phase d q) (j : Fin q) := velocityPushforward hS ((hW j).toLp fun x ↦ W x j) z
  let f (z : Phase d q) := fderiv ℝ ψ z (Pi.single i 1,0)
  let g (j : Fin q) (z : Phase d q) := fderiv ℝ ψ z (0,Pi.single j 1)
  let K (j : Fin q) : Lp ℝ 2 ν := velocityPushforward hS ((hW j).toLp fun x ↦ W x j)
  have hf : Integrable f ν := (directionalTest_memLp ν ψ hψ hc _).integrable (by norm_num)
  have hfx : Integrable (f ∘ S) μ :=
    (hS.integrable_comp hf.aestronglyMeasurable).2 hf
  have hg (j : Fin q) : MemLp (g j) 2 ν := directionalTest_memLp ν ψ hψ hc _
  have hG (j : Fin q) : Integrable (fun z ↦ g j z * F z j) ν := by
    simpa only [g,F] using directional_test_times_L2_integrable ν ψ hψ hc (0,Pi.single j 1) (K j)
  have hGX (j : Fin q) : Integrable (fun x ↦ g j (S x) * W x j) μ :=
    ((hg j).comp_measurePreserving hS).integrable_mul (hW j)
  have eqF (z : Phase d q) : fderiv ℝ ψ z (0,F z) = ∑ j, g j z * F z j :=
    apply_target_fderiv_as_coordinate_sum ψ z (F z)
  have eqW (x : A) : fderiv ℝ ψ (S x) (0,W x) = ∑ j, g j (S x) * W x j :=
    apply_target_fderiv_as_coordinate_sum ψ (S x) (W x)
  change (∫ z, f z + fderiv ℝ ψ z (0,F z) ∂ν) =
    ∫ x, f (S x) + fderiv ℝ ψ (S x) (0,W x) ∂μ
  simp_rw [eqF,eqW]
  change (∫ z, f z + ∑ j, g j z * F z j ∂ν) =
    ∫ x, (f ∘ S) x + ∑ j, g j (S x) * W x j ∂μ
  rw [integral_add hf (integrable_finset_sum _ (fun j _ ↦ hG j)),
    integral_add hfx (integrable_finset_sum _ (fun j _ ↦ hGX j)),
    integral_finset_sum _ (fun j _ ↦ hG j), integral_finset_sum _ (fun j _ ↦ hGX j)]
  have h₀ := integral_map (μ := μ) hS.measurable.aemeasurable (f := f) (by simpa [hS.map_eq] using hf.aestronglyMeasurable)
  rw [hS.map_eq] at h₀
  rw [h₀]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ velocityPushforward_pairing_test hS (hg j) (hW j))

#print axioms weak_directional_push
end
end WassersteinHarmonicMapUniqueness
