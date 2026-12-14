import MathProofs.WassersteinVerticalPrimitive
import MathProofs.WassersteinVerticalTraceL2
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Actual nonzero trace of an L² graph limit, reconstructed fiberwise. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem vertical_primitive_with_trace_of_graph_limit {B : Set X} (hB : MeasurableSet B)
    {F G : ℕ → X × ℝ → ℝ} (mf : ∀ n, MemLp (F n) 2 ν) (mg : ∀ n, MemLp (G n) 2 ν)
    {u v : Lp ℝ 2 ν}
    (fL : Tendsto (fun n ↦ (mf n).toLp (F n)) atTop (𝓝 u))
    (gL : Tendsto (fun n ↦ (mg n).toLp (G n)) atTop (𝓝 v))
    (ma : ∀ n, MemLp (fun x ↦ F n (x,0)) 2 (μ.restrict B))
    {a : Lp ℝ 2 (μ.restrict B)}
    (aL : Tendsto (fun n ↦ (ma n).toLp (fun x ↦ F n (x,0))) atTop (𝓝 a))
    (pr : ∀ n x, x ∈ B → ∀ s, 0 ≤ s → F n (x,s) = F n (x,0) + (∫ t in 0..s, G n (x,t))) :
    ∀ᵐ x ∂μ.restrict B,
      ContinuousOn (fun s ↦ a x + (∫ t in 0..s, v (x,t))) (Ici 0) ∧
      (∀ᵐ s ∂(volume : Measure ℝ).restrict (Ici 0),
        u (x,s) = a x + (∫ t in 0..s, v (x,t))) := by
  let U (n : ℕ) := (mf n).toLp (F n)
  let V (n : ℕ) := (mg n).toLp (G n)
  obtain ⟨i,hi,ai⟩ := (tendstoInMeasure_of_tendsto_Lp aL).exists_seq_tendsto_ae
  obtain ⟨j,hj,fj⟩ := (tendstoInMeasure_of_tendsto_Lp (fL.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨k,hk,gk⟩ := vertical_fiber_error_ae_subseq ((gL.comp hi.tendsto_atTop).comp hj.tendsto_atTop)
  let n (r : ℕ) := i (j (k r))
  have L : ∀ᵐ x ∂μ, ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun i ↦ U (n i) (x,t)) atTop (𝓝 (u (x,t))) :=
    ae_ae_of_ae_prod (fj.mono fun z hz ↦ hz.comp hk.tendsto_atTop)
  have Ueq : ∀ᵐ x ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), ∀ i, U i (x,t) = F i (x,t) :=
    ae_ae_of_ae_prod (ae_all_iff.mpr fun i ↦ (mf i).coeFn_toLp)
  have Veq : ∀ᵐ x ∂μ, ∀ i, ∀ᵐ t ∂(volume : Measure ℝ), V i (x,t) = G i (x,t) :=
    ae_all_iff.mpr (fun i ↦ ae_ae_of_ae_prod (mg i).coeFn_toLp)
  have vm : ∀ᵐ x ∂μ, ∀ i, MemLp (fun t ↦ V i (x,t)) 2 (volume : Measure ℝ) :=
    ae_all_iff.mpr fun i ↦ vertical_product_fiber_memLp (V i)
  have ea : ∀ᵐ x ∂μ.restrict B, ∀ r,
      (ma r).toLp (fun x ↦ F r (x,0)) x = F r (x,0) :=
    ae_all_iff.mpr (fun r ↦ (ma r).coeFn_toLp)
  have hm : μ.restrict B ≤ μ := Measure.restrict_le_self
  have memB : ∀ᵐ x ∂μ.restrict B, x ∈ B := ae_restrict_mem hB
  filter_upwards [ae_mono hm L, ae_mono hm Ueq, ae_mono hm Veq,
    ae_mono hm (vertical_product_fiber_memLp v), ae_mono hm vm, ae_mono hm gk,
    memB, ai, ea] with x hx hu hv mv mV kg hxB al eqA
  have la : Tendsto (fun r ↦ F (n r) (x,0)) atTop (𝓝 (a x)) := by
    simpa only [Function.comp_def,n,eqA] using (al.comp hj.tendsto_atTop).comp hk.tendsto_atTop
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
  refine ⟨continuousOn_const.add cont,?_⟩
  apply (ae_restrict_iff' measurableSet_Ici).2
  filter_upwards [hx,hu] with s hfl hfu hs
  have limU : Tendsto (fun i ↦ F (n i) (x,s)) atTop (𝓝 (u (x,s))) := by
    simpa only [hfu] using hfl
  let A (i : ℕ) := ∫ t in 0..s, V (n i) (x,t)
  let C := ∫ t in 0..s, v (x,t)
  have eq (i : ℕ) : F (n i) (x,s) = F (n i) (x,0) + A i := by
    rw [pr (n i) x hxB s hs]
    congr 1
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
  have limA' : Tendsto (fun i ↦ F (n i) (x,0) + A i) atTop (𝓝 (u (x,s))) := by
    simpa only [eq] using limU
  exact tendsto_nhds_unique limA' (la.add limA)

theorem vertical_continuous_trace_unique {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (he : f =ᵐ[(volume : Measure ℝ).restrict (Ici 0)] g) :
    f 0 = g 0 := by
  apply eqOn_of_ae_eq he hf hg _ (show (0:ℝ) ∈ Ici 0 from left_mem_Ici)
  rw [interior_Ici,closure_Ioi]

#print axioms vertical_primitive_with_trace_of_graph_limit
#print axioms vertical_continuous_trace_unique
end
end WassersteinHarmonicMapUniqueness
