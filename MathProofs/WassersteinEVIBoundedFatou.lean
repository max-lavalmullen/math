import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Semicontinuous

/-! A signed, uniformly bounded Fatou comparison with a convergent
sequence of integral upper bounds. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {S : Type*} [MeasurableSpace S]

theorem integral_le_tendsto_of_bounded_lower_tails (μ : Measure S) [IsFiniteMeasure μ]
    (f : ℕ → S → ℝ) (g : S → ℝ) (mf : ∀ n, Measurable (f n)) (mg : Measurable g)
    {C : ℝ} (bf : ∀ n x, |f n x| ≤ C) (bg : ∀ x, |g x| ≤ C)
    (lower : ∀ᵐ x ∂μ, ∀ r : ℝ, r < g x → ∀ᶠ n in atTop, r < f n x)
    {b : ℕ → ℝ} {b₀ : ℝ} (bL : Tendsto b atTop (𝓝 b₀))
    (upper : ∀ n, (∫ x,f n x ∂μ) ≤ b n) : (∫ x,g x ∂μ) ≤ b₀ := by
  let F (n : ℕ) (x : S) := ENNReal.ofReal (f n x+C)
  let G (x : S) := ENNReal.ofReal (g x+C)
  let c := ∫ _ : S,C ∂μ
  have IF (n : ℕ) : Integrable (f n) μ :=
    Integrable.of_bound (mf n).aestronglyMeasurable C (ae_of_all _ fun x ↦ by simpa using bf n x)
  have IG : Integrable g μ :=
    Integrable.of_bound mg.aestronglyMeasurable C (ae_of_all _ fun x ↦ by simpa using bg x)
  have nf (n : ℕ) (x : S) : 0 ≤ f n x+C := by linarith only [(abs_le.mp (bf n x)).1]
  have ng (x : S) : 0 ≤ g x+C := by linarith only [(abs_le.mp (bg x)).1]
  have EF (n : ℕ) : (∫⁻ x, F n x ∂μ) = ENNReal.ofReal ((∫ x, f n x ∂μ)+c) := by
    have H := ofReal_integral_eq_lintegral_ofReal ((IF n).add (integrable_const C)) (ae_of_all _ (nf n))
    change ENNReal.ofReal (∫ x, f n x+C ∂μ) = ∫⁻ x, F n x ∂μ at H
    rw [integral_add (IF n) (integrable_const C)] at H
    exact H.symm
  have EG : (∫⁻ x,G x ∂μ) = ENNReal.ofReal ((∫ x,g x ∂μ)+c) := by
    have H := ofReal_integral_eq_lintegral_ofReal (IG.add (integrable_const C)) (ae_of_all _ ng)
    change ENNReal.ofReal (∫ x, g x+C ∂μ) = ∫⁻ x, G x ∂μ at H
    rw [integral_add IG (integrable_const C)] at H
    exact H.symm
  have mb (n : ℕ) : 0 ≤ b n+c := by
    have I : 0 ≤ ∫ x, f n x+C ∂μ := integral_nonneg (nf n)
    rw [integral_add (IF n) (integrable_const C)] at I
    linarith only [I,upper n]
  have cb : 0 ≤ b₀+c := ge_of_tendsto' (bL.add_const c) mb
  have ae : ∀ᵐ x ∂μ, G x ≤ liminf (fun n ↦ F n x) atTop := by
    filter_upwards [lower] with x hx
    apply (le_liminf_iff (f:=atTop) (u:=fun n ↦ F n x)).mpr
    intro r hr
    have rt : r ≠ ⊤ := ne_top_of_lt hr
    have hlt : r.toReal-C < g x := by
      have h := (ENNReal.lt_ofReal_iff_toReal_lt rt).mp hr
      linarith only [h]
    filter_upwards [hx _ hlt] with n hn
    exact (ENNReal.lt_ofReal_iff_toReal_lt rt).mpr (by linarith only [hn])
  have H := (lintegral_mono_ae ae).trans (lintegral_liminf_le (fun n ↦ ((mf n).add_const C).ennreal_ofReal))
  have lim : Tendsto (fun n ↦ ENNReal.ofReal (b n+c)) atTop (𝓝 (ENNReal.ofReal (b₀+c))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (bL.add_const c)
  have upper' : ∀ᶠ n in atTop, (∫⁻ x,F n x ∂μ) ≤ ENNReal.ofReal (b n+c) :=
    Eventually.of_forall fun n ↦ (EF n).trans_le (ENNReal.ofReal_le_ofReal (add_le_add_right (upper n) _))
  have hh := H.trans ((liminf_le_liminf upper').trans_eq lim.liminf_eq)
  rw [EG] at hh
  exact le_of_add_le_add_right ((ENNReal.ofReal_le_ofReal_iff cb).mp hh)

#print axioms integral_le_tendsto_of_bounded_lower_tails
end
end WassersteinHarmonicMapUniqueness
