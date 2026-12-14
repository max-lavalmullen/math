import MathProofs.WassersteinWeightedMovingTraceLimit

/-! The linear Green boundary moment keeps only the normal trace. The
term carrying the scalar Dirichlet value vanishes by strong L². -/
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z I J : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] [Fintype J]
local notation "U" => (Lp ℝ 2 μ)

def unitL2 : Lp ℝ 2 μ := (memLp_const (1:ℝ)).toLp (fun _ => 1)

theorem unitL2_ae : (⇑(unitL2 (μ := μ))) =ᵐ[μ] (fun _ => (1:ℝ)) :=
  (memLp_const (1:ℝ)).coeFn_toLp

theorem linear_L2_integrable_bound {f : Z → ℝ} (fm : AEStronglyMeasurable f μ)
    {B : ℝ} (fb : ∀ x, ‖f x‖ ≤ B) (v : U) :
    Integrable (fun x => f x*v x) μ ∧
      ‖∫ x, f x*v x ∂μ‖ ≤ B*‖v‖*‖unitL2 (μ := μ)‖ := by
  have eq : (fun x => f x*v x*unitL2 (μ := μ) x) =ᵐ[μ] (fun x => f x*v x) :=
    unitL2_ae.mono fun x hx => by simp only [hx,mul_one]
  exact ⟨(weighted_L2_product_integrable f fm fb v (unitL2 (μ := μ))).congr eq,
    (by rw [← integral_congr_ae eq]; exact weighted_L2_inner_bound f fm fb v (unitL2 (μ := μ)))⟩

theorem linear_L2_moment_tendsto_moving {l : Filter I} {v : I → U} {v0 : U}
    (tv : Tendsto v l (𝓝 v0))
    {w : I → Z → ℝ} {w0 : Z → ℝ} {B : ℝ} {δ : I → ℝ}
    (m0 : AEStronglyMeasurable w0 μ) (b0w : ∀ x, ‖w0 x‖ ≤ B)
    (m : ∀ t, AEStronglyMeasurable (w t) μ) (d0 : Tendsto δ l (𝓝 0))
    (dif : ∀ᶠ t in l, ∀ x, ‖w t x-w0 x‖ ≤ δ t) :
    Tendsto (fun t => ∫ x, w t x*v t x ∂μ) l (𝓝 (∫ x, w0 x*v0 x ∂μ)) := by
  have H := weighted_L2_inner_tendsto_moving tv (tendsto_const_nhds (x := unitL2 (μ := μ)))
    m0 b0w m d0 dif
  have e (f : Z → ℝ) (a : U) : (∫ x, f x*a x*unitL2 (μ := μ) x ∂μ) = ∫ x, f x*a x ∂μ :=
    integral_congr_ae (unitL2_ae.mono fun x hx => by simp only [hx,mul_one])
  simpa only [e] using H

theorem vanishing_bounded_L2_moment {l : Filter I} {v : I → U}
    (tv : Tendsto v l (𝓝 0)) {w : I → Z → ℝ} {B : ℝ}
    (m : ∀ᶠ t in l, AEStronglyMeasurable (w t) μ)
    (b : ∀ᶠ t in l, ∀ x, ‖w t x‖ ≤ B) :
    Tendsto (fun t => ∫ x, w t x*v t x ∂μ) l (𝓝 0) := by
  have dn : Tendsto (fun t => B*‖v t‖*‖unitL2 (μ := μ)‖) l (𝓝 0) := by
    simpa using (tv.norm.const_mul B).mul_const ‖unitL2 (μ := μ)‖
  exact squeeze_zero_norm' ((m.and b).mono fun t h => (linear_L2_integrable_bound (h.1) (h.2) (v t)).2) dn

/-- Separate the three signed pieces of the projected Green flux. -/
theorem projected_green_moment_limit {l : Filter I}
    {A : J → I → U} {S b : I → U} {b0 : U}
    (ta : ∀ j, Tendsto (A j) l (𝓝 0)) (ts : Tendsto S l (𝓝 0)) (tb : Tendsto b l (𝓝 b0))
    {w : I → Z → ℝ} {w0 c : Z → ℝ} {B C : ℝ} {δ : I → ℝ}
    (m0 : AEStronglyMeasurable w0 μ) (b0w : ∀ x, ‖w0 x‖ ≤ B)
    (m : ∀ t, AEStronglyMeasurable (w t) μ) (d0 : Tendsto δ l (𝓝 0))
    (dif : ∀ᶠ t in l, ∀ x, ‖w t x-w0 x‖ ≤ δ t)
    (mc : AEStronglyMeasurable c μ) (C0 : 0 ≤ C) (cb : ∀ x, ‖c x‖ ≤ C)
    {K : J → I → Z → ℝ} {H : I → Z → ℝ} {D D' : ℝ}
    (km : ∀ j, ∀ᶠ t in l, AEStronglyMeasurable (K j t) μ)
    (kb : ∀ j, ∀ᶠ t in l, ∀ x, ‖K j t x‖ ≤ D)
    (hm : ∀ᶠ t in l, AEStronglyMeasurable (H t) μ)
    (hb : ∀ᶠ t in l, ∀ x, ‖H t x‖ ≤ D')
    {F : I → ℝ}
    (eq : ∀ᶠ t in l, F t =
      (∫ x, H t x*S t x ∂μ) -
      (∫ x, (w t x*c x)*b t x ∂μ) +
      ∑ j : J, ∫ x, K j t x*A j t x ∂μ) :
    Tendsto F l (𝓝 (-(∫ x, (w0 x*c x)*b0 x ∂μ))) := by
  have c0 (x : Z) : ‖w0 x*c x‖ ≤ B*C :=
    (norm_mul_le _ _).trans (mul_le_mul (b0w x) (cb x) (norm_nonneg _) ((norm_nonneg _).trans (b0w x)))
  have cd : ∀ᶠ t in l, ∀ x, ‖w t x*c x - w0 x*c x‖ ≤ δ t*C := by
    filter_upwards [dif] with t ht
    intro x
    rw [← sub_mul,norm_mul]
    exact mul_le_mul (ht x) (cb x) (norm_nonneg _) ((norm_nonneg _).trans (ht x))
  have dn : Tendsto (fun t => δ t*C) l (𝓝 0) := by simpa using d0.mul_const C
  have hA (j : J) := vanishing_bounded_L2_moment (ta j) (km j) (kb j)
  have hsum : Tendsto (fun t => ∑ j : J, ∫ x, K j t x*A j t x ∂μ) l (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => hA j)
  have B := linear_L2_moment_tendsto_moving tb (m0.mul mc) c0 (fun t => (m t).mul mc) dn cd
  simpa only [zero_sub,add_zero] using
    (((vanishing_bounded_L2_moment ts hm hb).sub B).add hsum).congr' (eq.mono fun _ h => h.symm)

#print axioms projected_green_moment_limit
end
end WassersteinHarmonicMapUniqueness
