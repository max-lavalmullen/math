import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniformly bounded directional test derivatives converge strongly in
the common finite phase-law L² space after pointwise convergence. -/
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem bounded_toLp_two_tendsto {A : Type*} [MeasurableSpace A] {ρ : Measure A} [IsFiniteMeasure ρ]
    {f : ℕ → A → ℝ} {g : A → ℝ} (hf : ∀ n, MemLp (f n) 2 ρ) (hg : MemLp g 2 ρ)
    {B : ℝ} (hB : 0 ≤ B) (h₁ : ∀ n x, ‖f n x‖ ≤ B) (h₂ : ∀ x, ‖g x‖ ≤ B)
    (h : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have m (n : ℕ) : AEStronglyMeasurable (fun x ↦ (f n x-g x)^2) ρ :=
    (((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).aemeasurable.pow_const _).aestronglyMeasurable
  have bd (n : ℕ) : ∀ᵐ x ∂ρ, ‖(f n x-g x)^2‖ ≤ (B+B)^2 := by
    filter_upwards [] with x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (h₁ n x) (h₂ x))) _
  have lim : ∀ᵐ x ∂ρ, Tendsto (fun n ↦ (f n x-g x)^2) atTop (𝓝 0) := by
    filter_upwards [] with x
    have cc : Tendsto (fun _ : ℕ ↦ g x) atTop (𝓝 (g x)) := tendsto_const_nhds
    have k := ((h x).sub cc).pow 2
    simpa only [sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0)] using k
  have T := tendsto_integral_of_dominated_convergence (fun _ ↦ (B+B)^2)
    m (integrable_const _) bd lim
  simp only [integral_zero] at T
  have eqq (n : ℕ) : ‖(hf n).toLp (f n) - hg.toLp g‖^2 =
      ∫ x, (f n x-g x)^2 ∂ρ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hg.toLp g), (hf n).coeFn_toLp, hg.coeFn_toLp]
      with x hsub hx hy
    change inner ℝ (((hf n).toLp (f n)-hg.toLp g) x) (((hf n).toLp (f n)-hg.toLp g) x) = _
    rw [hsub]
    simp only [Pi.sub_apply,hx,hy,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have T2 : Tendsto (fun n ↦ ‖(hf n).toLp (f n) - hg.toLp g‖^2) atTop (𝓝 0) := by
    simpa only [eqq] using T
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have T3 := Real.continuous_sqrt.continuousAt.tendsto.comp T2
  change Tendsto (fun n ↦ Real.sqrt (‖(hf n).toLp (f n) - hg.toLp g‖^2)) atTop (𝓝 (Real.sqrt 0)) at T3
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using T3

#print axioms bounded_toLp_two_tendsto
end
end WassersteinHarmonicMapUniqueness
