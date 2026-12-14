import MathProofs.WassersteinEVIRightStep
import MathProofs.WassersteinEVIBoundedFatou

/-! The integrated EVI is the actual limit of the resolvent windows.
The grid error is controlled at both endpoints and Fatou is applied
on the unshifted physical time interval. -/
open MeasureTheory Filter Set
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem interval_integrable_of_measurable_abs_bound {f : ℝ → ℝ}
    (mf : Measurable f) {C : ℝ} (bf : ∀ t, |f t| ≤ C) (r s : ℝ) :
    IntervalIntegrable f volume r s := by
  rw [intervalIntegrable_iff]
  letI : IsFiniteMeasure (volume.restrict (uIoc r s)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    simp [uIoc,Real.volume_Ioc]⟩
  exact Integrable.of_bound mf.aestronglyMeasurable C (ae_of_all _ fun t ↦ by simpa using bf t)

theorem interval_integral_mesh_endpoint_error {f : ℝ → ℝ}
    (mf : Measurable f) {C : ℝ} (bf : ∀ t, |f t| ≤ C)
    {h r s r' s' : ℝ} (C0 : 0 ≤ C)
    (hr : r ≤ r') (hs : s ≤ s') (hr' : r' ≤ r+h) (hs' : s' ≤ s+h) :
    (∫ t in r..s, f t) ≤ (∫ t in r'..s', f t)+2*C*h := by
  let I (a b : ℝ) := ∫ t in a..b,f t
  have ai (a b : ℝ) := interval_integrable_of_measurable_abs_bound mf bf a b
  have L := intervalIntegral.integral_add_adjacent_intervals (ai r r') (ai r' s')
  have R := intervalIntegral.integral_add_adjacent_intervals (ai r s) (ai s s')
  have B (a b : ℝ) (ab : a ≤ b) (dif : b-a ≤ h) : |I a b| ≤ C*h := by
    have j := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (f:=f) (C:=C) (fun x _ ↦ by simpa using bf x)
    rw [abs_of_nonneg (sub_nonneg.mpr ab),Real.norm_eq_abs] at j
    exact j.trans (mul_le_mul_of_nonneg_left dif C0)
  have left := (le_abs_self (I r r')).trans (B r r' hr (by linarith))
  have right := (neg_le_abs (I s s')).trans (B s s' hs (by linarith))
  linarith only [L,R,left,right]

theorem entropy_resolvent_integrated_EVI_at_one_start {E : X → ℝ}
    (gc : HasCommonBaseSquaredConvexity E) (lsc : LowerSemicontinuous E)
    {C : ℝ} (C0 : 0 ≤ C) (spread : ∀ u v, E u-E v ≤ C)
    {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (x : ℕ → ℕ → X)
    (step : ∀ n i, IsEntropyResolvent E (h n) (x n i) (x n (i+1)))
    (S : ℝ → X) (cS : Continuous S)
    (SL : ∀ t ≥ (0:ℝ), Tendsto (fun n ↦ resolventRightStep (h n) (x n) t) atTop (𝓝 (S t)))
    (y : X) {r s : ℝ} (r0 : 0 ≤ r) (rs : r ≤ s) :
    IntervalIntegrable (fun t ↦ E (S t)) volume r s ∧
      dist (S s) y ^ 2 / 2 + (∫ t in r..s, E (S t)-E y) ≤ dist (S r) y ^ 2 / 2 := by
  have eInt (a b : ℝ) : IntervalIntegrable (fun t ↦ E (S t)-E y) volume a b :=
    interval_integrable_of_measurable_abs_bound ((lsc.comp_continuous cS).measurable.sub_const _)
      (fun t ↦ abs_le.mpr ⟨by linarith [spread y (S t)],spread (S t) y⟩) a b
  refine ⟨?_,?_⟩
  · have H := (eInt r s).add (intervalIntegrable_const (c:=E y))
    simpa only [sub_add_cancel] using H
  let f (n : ℕ) (t : ℝ) := E (resolventRightStep (h n) (x n) t)-E y
  let g (t : ℝ) := E (S t)-E y
  let k (n : ℕ) (t : ℝ) := ⌈t/h n⌉₊
  let b (n : ℕ) := dist (resolventRightStep (h n) (x n) r) y^2/2 -
    dist (resolventRightStep (h n) (x n) s) y^2/2+2*C*h n
  let B := dist (S r) y^2/2-dist (S s) y^2/2
  have s0 : 0 ≤ s := r0.trans rs
  have bL : Tendsto b atTop (𝓝 B) := by
    have R := (((SL r r0).dist (tendsto_const_nhds (x:=y))).pow 2).div_const 2
    have T := (((SL s s0).dist (tendsto_const_nhds (x:=y))).pow 2).div_const 2
    simpa only [b,B,mul_zero,add_zero] using (R.sub T).add (hl.const_mul (2*C))
  have BD (z : X) : |E z-E y| ≤ C := abs_le.mpr ⟨by linarith [spread y z],spread z y⟩
  have roof (n : ℕ) : (∫ t in r..s, f n t) ≤ b n := by
    have kn : k n r ≤ k n s := Nat.ceil_le_ceil (div_le_div_of_nonneg_right rs (hp n).le)
    have eq : k n r+(k n s-k n r) = k n s := Nat.add_sub_cancel' kn
    have I := entropy_resolvent_rightStep_window_evi gc (hp n) (x n) (step n) y BD
      (k n r) (k n s-k n r)
    rw [eq] at I
    have R := resolvent_right_grid_bounds (hp n) r0
    have T := resolvent_right_grid_bounds (hp n) s0
    have J := interval_integral_mesh_endpoint_error
      (measurable_resolventRightStep_observable (h n) (x n) (fun u ↦ E u-E y))
      (fun t ↦ BD (resolventRightStep (h n) (x n) t)) C0 R.1 T.1 R.2.le T.2.le
    change (∫ t in r..s, f n t) ≤ (∫ t in (k n r:ℝ)*h n..(k n s:ℝ)*h n,f n t)+2*C*h n at J
    change dist (x n (k n s)) y^2/2 + (∫ t in (k n r:ℝ)*h n..(k n s:ℝ)*h n,f n t) ≤
      dist (x n (k n r)) y^2/2 at I
    change (∫ t in r..s, f n t) ≤ dist (x n (k n r)) y^2/2-dist (x n (k n s)) y^2/2+2*C*h n
    linarith only [I,J]
  let ν := (volume : Measure ℝ).restrict (Ioc r s)
  haveI : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure ℝ).restrict (Ioc r s)) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have tails : ∀ᵐ t ∂ν, ∀ a : ℝ, a < g t → ∀ᶠ n in atTop, a < f n t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    intro a ha
    have H : a+E y < E (S t) := by dsimp [g] at ha; linarith only [ha]
    filter_upwards [(SL t (r0.trans ht.1.le)).eventually (lsc (S t) (a+E y) H)] with n hn
    change E (resolventRightStep (h n) (x n) t)-E y > a
    linarith only [hn]
  have L := integral_le_tendsto_of_bounded_lower_tails ν f g
    (fun n ↦ measurable_resolventRightStep_observable (h n) (x n) (fun u ↦ E u-E y))
    ((lsc.comp_continuous cS).measurable.sub_const _) (fun n t ↦ BD _) (fun t ↦ BD _)
    tails bL (fun n ↦ by rw [← intervalIntegral.integral_of_le rs]; exact roof n)
  change (∫ t in Ioc r s, E (S t)-E y) ≤ B at L
  rw [← intervalIntegral.integral_of_le rs] at L
  dsimp [B] at L
  linarith only [L]

#print axioms interval_integral_mesh_endpoint_error
#print axioms entropy_resolvent_integrated_EVI_at_one_start
end
end WassersteinHarmonicMapUniqueness
