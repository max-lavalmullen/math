import MathProofs.WassersteinVerticalPrimitive
import Mathlib.MeasureTheory.Integral.Prod

/-! The near-boundary energy estimate for an actual zero-trace ACL state,
without presupposing membership in the zero-Dirichlet graph. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem vertical_strip_zero_bound_acl {u v : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (iu : IntegrableOn (fun t ↦ (u t)^2) (Ioc 0 T) volume)
    (iv : MemLp v 2 volume)
    (prim : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), u t = ∫ s in 0..t, v s) :
    (∫ t in Ioc 0 T, (u t)^2) ≤ T^2 * (∫ t in Ioc 0 T, (v t)^2) := by
  have iV : Integrable (fun t ↦ (v t)^2) volume := by
    simpa [Real.norm_eq_abs,sq_abs] using iv.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  let A := ∫ t in Ioc 0 T, (v t)^2
  have A₀ : 0 ≤ A := integral_nonneg (fun _ ↦ sq_nonneg _)
  have b : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), (u t)^2 ≤ T*A := by
    filter_upwards [prim, ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 T))]
      with t ht hts
    have Q := vertical_interval_sq_integral_of_integrable hts.1.le
      (vertical_interval_integrable_of_memLp iv t) iV.intervalIntegrable
    rw [sub_zero, intervalIntegral.integral_of_le (f := fun s ↦ (v s)^2) hts.1.le, ← ht] at Q
    have J : (∫ s in Ioc 0 t, (v s)^2) ≤ A :=
      setIntegral_mono_set iV.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans hts.2⟩)
    exact Q.trans ((mul_le_mul_of_nonneg_left J hts.1.le).trans
      (mul_le_mul_of_nonneg_right hts.2 A₀))
  have J := integral_mono_ae iu (integrable_const (T*A)) b
  rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero,
    max_eq_left hT, smul_eq_mul] at J
  simpa only [pow_two,mul_assoc,A] using J

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem vertical_strip_product_zero_bound_acl {F G : X × ℝ → ℝ} {B : Set X} {T : ℝ}
    (hT : 0 ≤ T) (hf : MemLp F 2 ν) (hg : MemLp G 2 ν)
    (prim : ∀ᵐ x ∂μ.restrict B,
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), F (x,t) = ∫ s in 0..t, G (x,s)) :
    (∫ z in B ×ˢ Ioc 0 T, (F z)^2 ∂ν) ≤
      T^2 * (∫ z in B ×ˢ Ioc 0 T, (G z)^2 ∂ν) := by
  let ρ := μ.restrict B
  let σ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have IF₀ : Integrable (fun z ↦ (F z)^2) ν := by
    simpa [Real.norm_eq_abs,sq_abs] using hf.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have IG₀ : Integrable (fun z ↦ (G z)^2) ν := by
    simpa [Real.norm_eq_abs,sq_abs] using hg.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have IF : Integrable (fun z ↦ (F z)^2) (ρ.prod σ) := by
    change Integrable _ ((μ.restrict B).prod ((volume : Measure ℝ).restrict (Ioc 0 T)))
    rw [Measure.prod_restrict]
    exact IF₀.integrableOn
  have IG : Integrable (fun z ↦ (G z)^2) (ρ.prod σ) := by
    change Integrable _ ((μ.restrict B).prod ((volume : Measure ℝ).restrict (Ioc 0 T)))
    rw [Measure.prod_restrict]
    exact IG₀.integrableOn
  have av : ∀ᵐ x ∂ρ, MemLp (fun t ↦ G (x,t)) 2 volume := by
    have E := ae_ae_of_ae_prod hg.coeFn_toLp
    have K : ∀ᵐ x ∂μ, MemLp (fun t ↦ G (x,t)) 2 volume := by
      filter_upwards [E, vertical_product_fiber_memLp (hg.toLp G)] with x h k
      exact k.ae_eq h
    exact ae_mono Measure.restrict_le_self K
  change (∫ z, (F z)^2 ∂((ν).restrict (B ×ˢ Ioc 0 T))) ≤
    T^2 * (∫ z, (G z)^2 ∂((ν).restrict (B ×ˢ Ioc 0 T)))
  rw [← Measure.prod_restrict, integral_prod _ IF, integral_prod _ IG, ← integral_const_mul]
  apply integral_mono_ae IF.integral_prod_left (IG.integral_prod_left.const_mul _)
  filter_upwards [IF.prod_right_ae, av, prim] with x ix vx px
  simpa only [σ] using vertical_strip_zero_bound_acl hT ix vx px

omit [SFinite μ] in
theorem vertical_strip_normalized_energy_vanishes {F G : X × ℝ → ℝ} {B : Set X}
    (hB : MeasurableSet B) {T : ℕ → ℝ} (Tp : ∀ n, 0 < T n) (Ta : Antitone T)
    (Tl : Tendsto T atTop (𝓝 0)) (hg : MemLp G 2 ν)
    (bd : ∀ n, (∫ z in B ×ˢ Ioc 0 (T n), (F z)^2 ∂ν) ≤
      (T n)^2 * (∫ z in B ×ˢ Ioc 0 (T n), (G z)^2 ∂ν)) :
    Tendsto (fun n ↦ (∫ z in B ×ˢ Ioc 0 (T n), (F z)^2 ∂ν) / (T n)^2)
      atTop (𝓝 0) := by
  let S (n : ℕ) := B ×ˢ Ioc 0 (T n)
  have Sa : Antitone S := fun i j hij _ hz ↦ ⟨hz.1,hz.2.1,hz.2.2.trans (Ta hij)⟩
  have empty : (⋂ n, S n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have Hz (n : ℕ) : z.2 ∈ Ioc 0 (T n) := (Set.mem_iInter.mp hz n).2
    exact (not_le_of_gt (Hz 0).1) (le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := z.2)) Tl (Eventually.of_forall fun n ↦ (Hz n).2))
  have hG : Integrable (fun z ↦ (G z)^2) ν := by
    simpa [Real.norm_eq_abs,sq_abs] using hg.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have L := Sa.tendsto_setIntegral (fun n ↦ hB.prod (measurableSet_Ioc (a:=0) (b:=T n))) hG.integrableOn
  rw [empty, setIntegral_empty] at L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
  · intro n
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  · intro n
    exact (div_le_iff₀ (sq_pos_of_pos (Tp n))).2 (by simpa only [mul_comm] using bd n)

omit [SFinite μ] in
theorem vertical_strip_cutoff_error_sq_vanishes {F : X × ℝ → ℝ} {B : Set X}
    {T : ℕ → ℝ} {C : ℝ}
    {D : ℕ → X × ℝ → ℝ}
    (dif : ∀ n, Integrable (fun z ↦ (D n z)^2) ν)
    (ifz : Integrable (fun z ↦ (F z)^2) ν)
    (bd : ∀ n, ∀ᵐ z ∂ν,
      (D n z)^2 ≤ (B ×ˢ Ioc 0 (T n)).indicator
        (fun z ↦ (C^2 / (T n)^2) * (F z)^2) z)
    (loc : Tendsto (fun n ↦ (∫ z in B ×ˢ Ioc 0 (T n), (F z)^2 ∂ν) / (T n)^2)
      atTop (𝓝 0))
    (hB : MeasurableSet B) :
    Tendsto (fun n ↦ ∫ z, (D n z)^2 ∂ν) atTop (𝓝 0) := by
  have H (n : ℕ) : (∫ z, (D n z)^2 ∂ν) ≤
      C^2 * ((∫ z in B ×ˢ Ioc 0 (T n), (F z)^2 ∂ν) / (T n)^2) := by
    let S := B ×ˢ Ioc 0 (T n)
    have hS : MeasurableSet S := hB.prod measurableSet_Ioc
    have integ := ((ifz.const_mul (C^2 / (T n)^2)).indicator hS)
    have hh := integral_mono_ae (dif n) integ (bd n)
    rw [integral_indicator hS, integral_const_mul] at hh
    convert hh using 1
    ring
  have L := (tendsto_const_nhds (x := C^2)).mul loc
  simp only [mul_zero] at L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) H

#print axioms vertical_strip_cutoff_error_sq_vanishes
#print axioms vertical_strip_normalized_energy_vanishes
#print axioms vertical_strip_zero_bound_acl
#print axioms vertical_strip_product_zero_bound_acl
end
end WassersteinHarmonicMapUniqueness
