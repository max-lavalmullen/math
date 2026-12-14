import MathProofs.WassersteinMollifierL1

/-! Interior commutation of a weak source derivative with a concrete compact
mollifier. The translated test fits inside the prescribed open source. -/
open ContinuousLinearMap Set Filter MeasureTheory
open scoped Convolution ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

def weakDirectionalDerivative (μ : Measure E) (U : Set E) (e : E) (g g' : E → ℝ) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ y, g y * fderiv ℝ ψ y e ∂μ) = -(∫ y, g' y * ψ y ∂μ)

theorem weakDirectionalDerivative_mollify {U : Set E} (e : E)
    {g g' : E → ℝ} (hg : LocallyIntegrable g μ)
    (hw : weakDirectionalDerivative μ U e g g')
    (p : ContDiffBump (0:E)) (x : E) (hx : Metric.closedBall x p.rOut ⊆ U) :
    fderiv ℝ (mollReal μ p g) x e = mollReal μ p g' x := by
  let m := p.normed μ
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let ψ : E → ℝ := fun y ↦ m (x-y)
  have hM : ContDiff ℝ ∞ m := p.contDiff_normed
  have hC : HasCompactSupport m := p.hasCompactSupport_normed
  have hψ : ContDiff ℝ ∞ ψ := hM.comp (contDiff_const.sub contDiff_id)
  have hψC : HasCompactSupport ψ :=
    hC.comp_homeomorph (Homeomorph.subLeft x)
  have hψS : tsupport ψ ⊆ Metric.closedBall x p.rOut := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hy' : x-y ∈ Function.support m := hy
    rw [p.support_normed_eq] at hy'
    apply Metric.ball_subset_closedBall
    rw [Metric.mem_ball,dist_comm,dist_eq_norm]
    simpa only [Metric.mem_ball,dist_zero_right] using hy'
  have hf (y : E) : fderiv ℝ ψ y e = -(fderiv ℝ m (x-y) e) := by
    have A : HasFDerivAt (fun y : E ↦ x-y) (-(ContinuousLinearMap.id ℝ E)) y := by
      simpa using (hasFDerivAt_const (x := y) x).sub (hasFDerivAt_id (𝕜:=ℝ) y)
    have B := (((hM.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).differentiable le_rfl)
      (x-y)).hasFDerivAt.comp y A
    change (fderiv ℝ (m ∘ (fun a : E ↦ x-a)) y) e = _
    rw [B.fderiv]
    simp
  have D := hw ψ hψ hψC (hψS.trans hx)
  simp_rw [hf,mul_neg,integral_neg,neg_inj] at D
  have eL : L.flip = L := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  have R : (mollReal μ p g) = g ⋆[L, μ] m := by
    change m ⋆[L, μ] g = _
    rw [← convolution_flip]
    exact congrArg (fun K ↦ g ⋆[K, μ] m) eL
  rw [R, (hC.hasFDerivAt_convolution_right L hg (hM.of_le (by simp)) x).fderiv]
  have estI : Integrable
      (fun y ↦ (L.precompR E) (g y) (fderiv ℝ m (x-y))) μ :=
    (hC.fderiv ℝ).convolutionExists_right (L.precompR E) hg
      (hM.continuous_fderiv (by simp)) x
  change ((ContinuousLinearMap.apply ℝ ℝ e)
    (∫ y, (L.precompR E) (g y) (fderiv ℝ m (x-y)) ∂μ)) = mollReal μ p g' x
  rw [← (ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm estI]
  change (∫ y, g y * fderiv ℝ m (x-y) e ∂μ) =
    ∫ y, m y * g' (x-y) ∂μ
  rw [D]
  have QQ : (g' ⋆[L, μ] m) x = ∫ y, g' y * ψ y ∂μ := rfl
  rw [← QQ]
  change (g' ⋆[L, μ] m) x = (m ⋆[L, μ] g') x
  rw [← convolution_flip, eL]

#print axioms weakDirectionalDerivative_mollify
end
end WassersteinHarmonicMapUniqueness
