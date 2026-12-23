import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinScalarNormalization
import MathProofs.WassersteinWeakDerivativeMollification
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-! Actual mollification of a weak harmonic Sobolev lift is harmonic on
every genuine interior collar. This does not assume harmonic measure. -/
open ContinuousLinearMap MeasureTheory Set Filter InnerProductSpace
open scoped Convolution ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem fderiv_mollReal_right_integral (p : ContDiffBump (0:E))
    {g : E → ℝ} (hg : LocallyIntegrable g ℒ) (x z : E) :
    fderiv ℝ (mollReal ℒ p g) x z = ∫ y, g y * fderiv ℝ (p.normed ℒ) (x-y) z := by
  let K : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let m := p.normed ℒ
  have sm : ContDiff ℝ ∞ m := p.contDiff_normed
  have cp : HasCompactSupport m := p.hasCompactSupport_normed
  have flip : K.flip = K := by ext a b; exact mul_comm _ _
  have eq : mollReal ℒ p g = g ⋆[K,ℒ] m := by
    change m ⋆[K,ℒ] g = _
    rw [← convolution_flip]
    exact congrArg (fun J ↦ g ⋆[J,ℒ] m) flip
  rw [eq,(cp.hasFDerivAt_convolution_right K hg (sm.of_le (by simp)) x).fderiv]
  have hi : Integrable (fun y ↦ (K.precompR E) (g y) (fderiv ℝ m (x-y))) ℒ :=
    (cp.fderiv ℝ).convolutionExists_right (K.precompR E) hg
      (sm.continuous_fderiv (by simp)) x
  change ((ContinuousLinearMap.apply ℝ ℝ z)
    (∫ y, (K.precompR E) (g y) (fderiv ℝ m (x-y)))) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ z).integral_comp_comm hi]
  rfl

theorem weak_harmonic_mollification_is_harmonic {Ω V : Set E} (hV : IsOpen V)
    {u : E → ℝ} {G : E → E}
    (uL : LocallyIntegrable u ℒ)
    (gL : ∀ z : E, LocallyIntegrable (directionGrad G z) ℒ)
    (w : ∀ z : E, weakDirectionalDerivative ℒ Ω z u (directionGrad G z))
    (harm : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ y, inner ℝ (G y) (gradient ψ y)) = 0)
    (p : ContDiffBump (0:E)) (hx : ∀ x ∈ V, Metric.closedBall x p.rOut ⊆ Ω) :
    HarmonicOnNhd (mollReal ℒ p u) V := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let m := p.normed ℒ
  have sm : ContDiff ℝ ∞ m := p.contDiff_normed
  have cp : HasCompactSupport m := p.hasCompactSupport_normed
  let K : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have smooth : ContDiff ℝ 2 (mollReal ℒ p u) :=
    cp.contDiff_convolution_left K (contDiff_infty.mp sm 2) uL
  have eq (x : E) (hxV : x ∈ V) : (Δ (mollReal ℒ p u)) x = 0 := by
    let ψ : E → ℝ := fun y ↦ m (x-y)
    have smψ : ContDiff ℝ ∞ ψ := sm.comp (contDiff_const.sub contDiff_id)
    have cpψ : HasCompactSupport ψ := cp.comp_homeomorph (Homeomorph.subLeft x)
    have inψ : tsupport ψ ⊆ Ω := by
      apply subset_trans _ (hx x hxV)
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      have hy' : x-y ∈ Function.support m := hy
      rw [p.support_normed_eq] at hy'
      apply Metric.ball_subset_closedBall
      rw [Metric.mem_ball,dist_comm,dist_eq_norm]
      simpa only [Metric.mem_ball,dist_zero_right] using hy'
    have ψd (y z : E) : fderiv ℝ ψ y z = -(fderiv ℝ m (x-y) z) := by
      have A : HasFDerivAt (fun y : E ↦ x-y) (-(ContinuousLinearMap.id ℝ E)) y := by
        simpa using (hasFDerivAt_const (x := y) x).sub (hasFDerivAt_id (𝕜 := ℝ) y)
      have B := (((sm.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).differentiable le_rfl)
        (x-y)).hasFDerivAt.comp y A
      change fderiv ℝ (m ∘ (fun a : E ↦ x-a)) y z = _
      rw [B.fderiv]
      simp
    have two (i : Fin d) : iteratedFDeriv ℝ 2 (mollReal ℒ p u) x ![e i,e i] =
        ∫ y, directionGrad G (e i) y * fderiv ℝ m (x-y) (e i) := by
      rw [iteratedFDeriv_two_apply]
      change (fderiv ℝ (fderiv ℝ (mollReal ℒ p u)) x (e i)) (e i) = _
      let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i)
      have D : DifferentiableAt ℝ (fderiv ℝ (mollReal ℒ p u)) x :=
        (smooth.contDiffAt.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
      have q : fderiv ℝ (fun y ↦ fderiv ℝ (mollReal ℒ p u) y (e i)) x (e i) =
          (fderiv ℝ (fderiv ℝ (mollReal ℒ p u)) x (e i)) (e i) := by
        change fderiv ℝ (L ∘ fderiv ℝ (mollReal ℒ p u)) x (e i) = _
        rw [fderiv_comp x L.differentiableAt D,L.fderiv,ContinuousLinearMap.comp_apply]
        rfl
      rw [← q]
      have a : (fun y ↦ fderiv ℝ (mollReal ℒ p u) y (e i)) =ᶠ[𝓝 x]
          mollReal ℒ p (directionGrad G (e i)) := by
        filter_upwards [hV.mem_nhds hxV] with y hy
        exact weakDirectionalDerivative_mollify (e i) uL (w (e i)) p y (hx y hy)
      rw [a.fderiv_eq]
      exact fderiv_mollReal_right_integral p (gL (e i)) x (e i)
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp_rw [two]
    have hi (i : Fin d) : Integrable (fun y ↦ directionGrad G (e i) y *
        fderiv ℝ m (x-y) (e i)) ℒ := by
      exact (cp.fderiv_apply ℝ (e i)).convolutionExists_right K (gL (e i))
        ((sm.continuous_fderiv (by simp)).clm_apply continuous_const) x
    rw [← integral_finset_sum _ (fun i _ ↦ hi i),← neg_zero]
    have point (y : E) : (∑ i, directionGrad G (e i) y * fderiv ℝ m (x-y) (e i)) =
      -(inner ℝ (G y) (gradient ψ y)) := by
      rw [show (∑ i, directionGrad G (e i) y * fderiv ℝ m (x-y) (e i)) =
          -(∑ i, (G y) i * (gradient ψ y) i) from by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have e₁ : directionGrad G (e i) y = (G y) i := EuclideanSpace.inner_basisFun_real (Fin d) (G y) i
        have e₂ : (gradient ψ y) i = -(fderiv ℝ m (x-y) (e i)) := by
          rw [← EuclideanSpace.inner_basisFun_real (Fin d) (gradient ψ y) i, gradient_inner_eq_fderiv, ψd]
        rw [e₁,e₂]
        ring]
      simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]
    simp_rw [point,integral_neg,harm ψ smψ cpψ inψ]
  intro x xx
  refine ⟨smooth.contDiffAt,?_⟩
  filter_upwards [hV.mem_nhds xx] with y hy
  exact eq y hy

#print axioms fderiv_mollReal_right_integral
#print axioms weak_harmonic_mollification_is_harmonic
end
end WassersteinHarmonicMapUniqueness
