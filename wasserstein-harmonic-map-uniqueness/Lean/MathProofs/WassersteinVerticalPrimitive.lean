import MathProofs.WassersteinVerticalFTC
import MathProofs.WassersteinVerticalSliceSelection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An L² limit of profiles pinned to zero on the bottom of a strip
agrees almost everywhere on each good fiber with its continuous
primitive. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem vertical_interval_integrable_of_memLp {v : ℝ → ℝ} (m : MemLp v 2 volume) (s : ℝ) :
    IntervalIntegrable v volume 0 s := by
  rw [intervalIntegrable_iff, uIoc]
  exact (m.mono_measure Measure.restrict_le_self).integrable (by norm_num)

theorem vertical_primitive_sq_bound {v : ℝ → ℝ} (m : MemLp v 2 volume) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in 0..s, v t)^2 ≤ s * (∫ t, (v t)^2) := by
  have it : Integrable (fun t ↦ (v t)^2) volume := by
    simpa [Real.norm_eq_abs,sq_abs] using m.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have B := vertical_interval_sq_integral_of_integrable hs (vertical_interval_integrable_of_memLp m s)
    it.intervalIntegrable
  rw [sub_zero,intervalIntegral.integral_of_le (f := fun t ↦ (v t)^2) hs] at B
  exact B.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral it (Eventually.of_forall fun _ ↦ sq_nonneg _)) hs)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem vertical_product_fiber_memLp (G : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, MemLp (fun t : ℝ ↦ G (x,t)) 2 volume := by
  have i : Integrable (fun z ↦ (G z)^2) ν := by
    simpa [Real.norm_eq_abs,sq_abs] using (Lp.memLp G).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  filter_upwards [i.prod_right_ae] with x hx
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ G (x,t)) volume :=
    ((Lp.stronglyMeasurable G).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hm).mpr hx

theorem vertical_zero_primitive_of_graph_limit {B : Set X} (hB : MeasurableSet B)
    {F G : ℕ → X × ℝ → ℝ} (mf : ∀ n, MemLp (F n) 2 ν) (mg : ∀ n, MemLp (G n) 2 ν)
    {u v : Lp ℝ 2 ν}
    (fL : Tendsto (fun n ↦ (mf n).toLp (F n)) atTop (𝓝 u))
    (gL : Tendsto (fun n ↦ (mg n).toLp (G n)) atTop (𝓝 v))
    (pr : ∀ n x, x ∈ B → ∀ s, 0 ≤ s → F n (x,s) = ∫ t in 0..s, G n (x,t)) :
    ∀ᵐ x ∂μ.restrict B,
      ContinuousOn (fun s ↦ ∫ t in 0..s, v (x,t)) (Ici 0) ∧
      (∀ᵐ s ∂(volume : Measure ℝ).restrict (Ici 0),
        u (x,s) = ∫ t in 0..s, v (x,t)) := by
  let U (n : ℕ) := (mf n).toLp (F n)
  let V (n : ℕ) := (mg n).toLp (G n)
  obtain ⟨j,hj,fj⟩ := (tendstoInMeasure_of_tendsto_Lp fL).exists_seq_tendsto_ae
  obtain ⟨k,hk,gk⟩ := vertical_fiber_error_ae_subseq (gL.comp hj.tendsto_atTop)
  let n (i : ℕ) := j (k i)
  have L : ∀ᵐ x ∂μ, ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun i ↦ U (n i) (x,t)) atTop (𝓝 (u (x,t))) :=
    ae_ae_of_ae_prod (fj.mono fun z hz ↦ hz.comp hk.tendsto_atTop)
  have Ueq : ∀ᵐ x ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), ∀ i, U i (x,t) = F i (x,t) :=
    ae_ae_of_ae_prod (ae_all_iff.mpr fun i ↦ (mf i).coeFn_toLp)
  have Veq : ∀ᵐ x ∂μ, ∀ i, ∀ᵐ t ∂(volume : Measure ℝ), V i (x,t) = G i (x,t) :=
    ae_all_iff.mpr (fun i ↦ ae_ae_of_ae_prod (mg i).coeFn_toLp)
  have vm : ∀ᵐ x ∂μ, ∀ i, MemLp (fun t ↦ V i (x,t)) 2 (volume : Measure ℝ) :=
    ae_all_iff.mpr fun i ↦ vertical_product_fiber_memLp (V i)
  apply (ae_restrict_iff' hB).2
  filter_upwards [L,Ueq,Veq,vertical_product_fiber_memLp v,vm,gk] with x hx hu hv mv mV kg hxB
  have vv : ∀ s, IntervalIntegrable (fun t ↦ v (x,t)) volume 0 s :=
    vertical_interval_integrable_of_memLp mv
  have cont : ContinuousOn (fun s ↦ ∫ t in 0..s, v (x,t)) (Ici 0) := by
    intro s hs
    have T : 0 < s+1 := by have h : 0 ≤ s := hs; linarith
    have C := intervalIntegral.continuousOn_primitive_interval' (vv (s+1)) (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 (s+1))
    rw [uIcc_of_le T.le] at C
    have C' := C s (show s ∈ Icc (0:ℝ) (s+1) from ⟨hs,by linarith⟩)
    have he : Icc (0:ℝ) (s+1) =ᶠ[𝓝 s] Ici 0 := by
      filter_upwards [Iio_mem_nhds (show s < s+1 by linarith)] with y hy
      apply propext
      change (0 ≤ y ∧ y ≤ s+1) ↔ 0 ≤ y
      exact ⟨And.left, fun h ↦ ⟨h, (show y < s+1 from hy).le⟩⟩
    exact C'.congr_set he
  refine ⟨cont,?_⟩
  apply (ae_restrict_iff' measurableSet_Ici).2
  filter_upwards [hx,hu] with s hfl hfu hs
  have limU : Tendsto (fun i ↦ F (n i) (x,s)) atTop (𝓝 (u (x,s))) := by
    simpa only [hfu] using hfl
  let A (i : ℕ) := ∫ t in 0..s, V (n i) (x,t)
  let C := ∫ t in 0..s, v (x,t)
  have eq (i : ℕ) : F (n i) (x,s) = A i := by
    rw [pr (n i) x hxB s hs]
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.mono (hv (n i)) (fun _ h _ ↦ h.symm))
  have E (i : ℕ) : (A i-C)^2 ≤ s * (∫ t, (V (n i) (x,t)-v (x,t))^2) := by
    have m := (mV (n i)).sub mv
    unfold A C
    rw [← intervalIntegral.integral_sub (vertical_interval_integrable_of_memLp (mV (n i)) s) (vv s)]
    exact vertical_primitive_sq_bound m hs
  have K : Tendsto (fun i ↦ ∫ t, (V (n i) (x,t)-v (x,t))^2) atTop (𝓝 0) := by
    simpa [n,V,Real.norm_eq_abs,sq_abs,Function.comp_def] using kg
  have d : Tendsto (fun i ↦ (A i-C)^2) atTop (𝓝 0) := by
    have U := (tendsto_const_nhds (x := s)).mul K
    simp only [mul_zero] at U
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds U (fun i ↦ sq_nonneg _) E
  have d' := (Real.continuous_sqrt.tendsto (0:ℝ)).comp d
  have d0 : Tendsto (fun i ↦ A i-C) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.norm_eq_abs,Real.sqrt_zero] using d'
  have limA : Tendsto A atTop (𝓝 C) := by
    simpa only [sub_add_cancel,zero_add] using d0.add (tendsto_const_nhds (x := C))
  have limA' : Tendsto A atTop (𝓝 (u (x,s))) := by simpa only [eq] using limU
  exact tendsto_nhds_unique limA' limA

#print axioms vertical_zero_primitive_of_graph_limit
end
end WassersteinHarmonicMapUniqueness
