import MathProofs.WassersteinWeightedMovingTraceLimit

/-! Strong inward scalar and gradient traces justify the quadratic
Rellich moment and the linear Green moment with moving cutoff values. -/
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z I J : Type*} [MeasurableSpace Z] {μ : Measure Z} [Fintype J]
local notation "U" => (Lp ℝ 2 μ)

theorem projected_rellich_moment_limit {l : Filter I}
    {a : J → I → U} {b : I → U} {b0 : U}
    (ta : ∀ j, Tendsto (a j) l (𝓝 0)) (tb : Tendsto b l (𝓝 b0))
    {w : I → Z → ℝ} {w0 c : Z → ℝ} {B C : ℝ} {δ : I → ℝ}
    (m0 : AEStronglyMeasurable w0 μ) (b0w : ∀ x, ‖w0 x‖ ≤ B)
    (m : ∀ t, AEStronglyMeasurable (w t) μ) (d0 : Tendsto δ l (𝓝 0))
    (dif : ∀ᶠ t in l, ∀ x, ‖w t x - w0 x‖ ≤ δ t)
    (mc : AEStronglyMeasurable c μ) (C0 : 0 ≤ C) (cb : ∀ x, ‖c x‖ ≤ C) :
    Tendsto (fun t => ∫ x, w t x*((∑ j : J, (a j t x)^2)-c x*(b t x)^2) ∂μ)
        l (𝓝 (-(∫ x, w0 x*c x*(b0 x)^2 ∂μ))) := by
  classical
  let L (j : J) (t : I) := ∫ x, w t x*a j t x*a j t x ∂μ
  let K (t : I) := ∫ x, (w t x*c x)*b t x*b t x ∂μ
  have hL (j : J) : Tendsto (L j) l (𝓝 0) := by
    have D := weighted_L2_inner_tendsto_moving (ta j) (ta j) m0 b0w m d0 dif
    have Z : (∫ x, w0 x*(0:U) x*(0:U) x ∂μ) = 0 := by
      have e := Lp.coeFn_zero ℝ 2 μ
      calc
        _ = ∫ _ : Z, (0:ℝ) ∂μ :=
          integral_congr_ae (e.mono fun x hx => by simp only [show (0:U) x = 0 from hx,mul_zero])
        _ = _ := integral_zero Z ℝ
    rw [Z] at D
    exact D
  have hS : Tendsto (fun t => ∑ j : J, L j t) l (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => hL j)
  have c0 : ∀ x, ‖w0 x*c x‖ ≤ B*C := fun x =>
    (norm_mul_le _ _).trans (mul_le_mul (b0w x) (cb x) (norm_nonneg _) ((norm_nonneg _).trans (b0w x)))
  have cd : ∀ᶠ t in l, ∀ x, ‖w t x*c x - w0 x*c x‖ ≤ δ t*C := by
    filter_upwards [dif] with t ht
    intro x
    rw [← sub_mul,norm_mul]
    exact mul_le_mul (ht x) (cb x) (norm_nonneg _) ((norm_nonneg _).trans (ht x))
  have dn : Tendsto (fun t => δ t*C) l (𝓝 0) := by simpa using d0.mul_const C
  have hK : Tendsto K l (𝓝 (∫ x, (w0 x*c x)*b0 x*b0 x ∂μ)) :=
    weighted_L2_inner_tendsto_moving tb tb (m0.mul mc) c0 (fun t => (m t).mul mc) dn cd
  have he : (fun t => (∑ j : J, L j t)-K t) =ᶠ[l]
    (fun t => ∫ x, w t x*((∑ j : J, (a j t x)^2)-c x*(b t x)^2) ∂μ) := by
    filter_upwards [dif] with t ht
    have W (x : Z) : ‖w t x‖ ≤ δ t+B := by
      simpa only [sub_add_cancel] using ((norm_add_le (w t x-w0 x) (w0 x)).trans
        (add_le_add (ht x) (b0w x)))
    have IA (j : J) : Integrable (fun x => w t x*a j t x*a j t x) μ :=
      weighted_L2_product_integrable _ (m t) W _ _
    have IK : Integrable (fun x => (w t x*c x)*b t x*b t x) μ :=
      weighted_L2_product_integrable _ ((m t).mul mc) (fun x =>
        (norm_mul_le _ _).trans (mul_le_mul (W x) (cb x) (norm_nonneg _) ((norm_nonneg _).trans (W x)))) _ _
    change (∑ j : J, ∫ x, w t x*a j t x*a j t x ∂μ) - (∫ x, _ ∂μ) = _
    rw [← integral_finset_sum _ (fun j _ => IA j),← integral_sub
      (integrable_finset_sum _ (fun j _ => IA j)) IK]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change (∑ j : J, w t x*a j t x*a j t x) - (w t x*c x)*b t x*b t x =
      w t x*((∑ j : J, (a j t x)^2)-c x*(b t x)^2)
    rw [mul_sub,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro j hj; ring
    · ring
  have ee : (∫ x, (w0 x*c x)*b0 x*b0 x ∂μ) = ∫ x, w0 x*c x*(b0 x)^2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [ee] at hK
  simpa only [zero_sub] using (hS.sub hK).congr' he

#print axioms projected_rellich_moment_limit
end
end WassersteinHarmonicMapUniqueness
