import MathProofs.WassersteinVerticalLine
import MathProofs.WassersteinL2Multiplier
import MathProofs.WassersteinZeroDirichletSupport
import Mathlib.MeasureTheory.Integral.Prod

/-! Product-strip inequalities and their extension by actual L² closure. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem vertical_strip_smooth_product {F G : X × ℝ → ℝ} {B : Set X} {T : ℝ}
    (hT : 0 ≤ T) (hB : MeasurableSet B)
    (hf : MemLp F 2 ν) (hg : MemLp G 2 ν)
    (smooth : ∀ x ∈ B, ContDiff ℝ 1 (fun t ↦ F (x,t)))
    (zero : ∀ x ∈ B, F (x,0) = 0)
    (dF : ∀ x ∈ B, ∀ t, deriv (fun s ↦ F (x,s)) t = G (x,t)) :
    (∫ z in B ×ˢ Ioc 0 T, (F z)^2 ∂ν) ≤
      T^2 * (∫ z in B ×ˢ Ioc 0 T, (G z)^2 ∂ν) := by
  let ρ := μ.restrict B
  let σ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have IF : Integrable (fun z ↦ (F z)^2) (ρ.prod σ) := by
    change Integrable _ ((μ.restrict B).prod ((volume : Measure ℝ).restrict (Ioc 0 T)))
    rw [Measure.prod_restrict]
    exact (by simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (by decide : (2:ℕ) ≠ 0) :
      Integrable (fun z ↦ (F z)^2) ν).integrableOn
  have IG : Integrable (fun z ↦ (G z)^2) (ρ.prod σ) := by
    change Integrable _ ((μ.restrict B).prod ((volume : Measure ℝ).restrict (Ioc 0 T)))
    rw [Measure.prod_restrict]
    exact (by simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow (by decide : (2:ℕ) ≠ 0) :
      Integrable (fun z ↦ (G z)^2) ν).integrableOn
  change (∫ z, (F z)^2 ∂((ν).restrict (B ×ˢ Ioc 0 T))) ≤
    T^2 * (∫ z, (G z)^2 ∂((ν).restrict (B ×ˢ Ioc 0 T)))
  rw [← Measure.prod_restrict, integral_prod _ IF, integral_prod _ IG, ← integral_const_mul]
  apply integral_mono_ae IF.integral_prod_left (IG.integral_prod_left.const_mul _)
  apply (ae_restrict_iff' hB).2
  exact Eventually.of_forall fun x hx ↦ by
    have P := vertical_strip_zero_bound (smooth x hx) (zero x hx) hT
    simpa only [dF x hx, intervalIntegral.integral_of_le hT] using P

omit [SFinite μ] in
theorem w_vertical_cut_norm_sq {S : Set (X × ℝ)} (hS : MeasurableSet S)
    (a : Lp ℝ 2 ν) :
    ‖vectorLpCut hS a‖^2 = ∫ z in S, (a z)^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have e (x : X × ℝ) (hx : x ∈ S) :
      ((S.indicator (⇑a)) x)^2 = (a x)^2 := by simp [hx]
  calc
    (∫ x, inner ℝ (vectorLpCut hS a x) (vectorLpCut hS a x) ∂ν) =
        ∫ x, S.indicator (fun z ↦ (a z)^2) x ∂ν := by
      apply integral_congr_ae
      filter_upwards [vectorLpCut_coe hS a] with x hx
      rw [hx,real_inner_self_eq_norm_sq]
      by_cases hs : x ∈ S <;> simp [hs]
    _ = _ := integral_indicator hS

theorem vertical_strip_L2_closure {B : Set X} {T : ℝ}
    (hT : 0 ≤ T) (hB : MeasurableSet B)
    {F G : ℕ → X × ℝ → ℝ} (hf : ∀ n, MemLp (F n) 2 ν) (hg : ∀ n, MemLp (G n) 2 ν)
    {a b : Lp ℝ 2 ν}
    (limF : Tendsto (fun n ↦ (hf n).toLp (F n)) atTop (𝓝 a))
    (limG : Tendsto (fun n ↦ (hg n).toLp (G n)) atTop (𝓝 b))
    (smooth : ∀ n x, x ∈ B → ContDiff ℝ 1 (fun t ↦ F n (x,t)))
    (zero : ∀ n x, x ∈ B → F n (x,0) = 0)
    (dF : ∀ n x, x ∈ B → ∀ t, deriv (fun s ↦ F n (x,s)) t = G n (x,t)) :
    (∫ z in B ×ˢ Ioc 0 T, (a z)^2 ∂ν) ≤
      T^2 * (∫ z in B ×ˢ Ioc 0 T, (b z)^2 ∂ν) := by
  let S := B ×ˢ Ioc 0 T
  have hS : MeasurableSet S := hB.prod measurableSet_Ioc
  have P (n : ℕ) : ‖vectorLpCut hS ((hf n).toLp (F n))‖^2 ≤
      T^2 * ‖vectorLpCut hS ((hg n).toLp (G n))‖^2 := by
    rw [w_vertical_cut_norm_sq,w_vertical_cut_norm_sq]
    have f : ∀ᵐ z ∂((ν).restrict S), (hf n).toLp (F n) z = F n z := ae_mono (Measure.restrict_le_self (s := S)) ((hf n).coeFn_toLp)
    have g : ∀ᵐ z ∂((ν).restrict S), (hg n).toLp (G n) z = G n z := ae_mono (Measure.restrict_le_self (s := S)) ((hg n).coeFn_toLp)
    rw [integral_congr_ae (f.mono fun _ h ↦ congrArg (· ^ (2:ℕ)) h),
      integral_congr_ae (g.mono fun _ h ↦ congrArg (· ^ (2:ℕ)) h)]
    exact vertical_strip_smooth_product hT hB (hf n) (hg n) (smooth n) (zero n) (dF n)
  have L := ((vectorLpCut_continuous hS).continuousAt.tendsto.comp limF).norm.pow 2
  have R := (tendsto_const_nhds (x := T^2)).mul (((vectorLpCut_continuous hS).continuousAt.tendsto.comp limG).norm.pow 2)
  have H := le_of_tendsto_of_tendsto L R (Eventually.of_forall P)
  rw [w_vertical_cut_norm_sq,w_vertical_cut_norm_sq] at H
  exact H

#print axioms vertical_strip_smooth_product
#print axioms vertical_strip_L2_closure
end
end WassersteinHarmonicMapUniqueness
