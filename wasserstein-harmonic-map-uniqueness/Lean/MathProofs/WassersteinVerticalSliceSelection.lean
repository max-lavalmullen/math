import MathProofs.WassersteinL2Multiplier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Strong L² convergence on a product admits one subsequence with
strong L² convergence on almost every fiber, not just pointwise
convergence on almost every pair. -/
open MeasureTheory Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {σ : Measure Y} [SFinite μ] [SFinite σ]

theorem vertical_fiber_error_ae_subseq {F : ℕ → Lp H 2 (μ.prod σ)} {u : Lp H 2 (μ.prod σ)}
    (lim : Tendsto F atTop (𝓝 u)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ ∫ y, ‖F (k n) (x,y) - u (x,y)‖ ^ 2 ∂σ)
        atTop (𝓝 0) := by
  let g (n : ℕ) (z : X × Y) := ‖F n z-u z‖^2
  have im (n : ℕ) : Integrable (g n) (μ.prod σ) :=
    ((Lp.memLp (F n)).sub (Lp.memLp u)).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have ig (n : ℕ) : Integrable (fun x ↦ ∫ y, g n (x,y) ∂σ) μ := (im n).integral_prod_left
  let L (n : ℕ) := (ig n).toL1 (fun x ↦ ∫ y, g n (x,y) ∂σ)
  have S (n : ℕ) : ‖L n‖ = ‖F n-u‖^2 := by
    have m := (Lp.memLp (F n)).sub (Lp.memLp u)
    have eq : m.toLp (fun z ↦ F n z-u z) = F n-u := by
      apply Lp.ext
      filter_upwards [m.coeFn_toLp,Lp.coeFn_sub (F n) u] with z h₁ h₂
      exact h₁.trans h₂.symm
    rw [← eq,w_l2_norm_sq]
    change ‖(ig n).toL1 _‖ = ∫ z, g n z ∂(μ.prod σ)
    rw [Integrable.norm_toL1]
    simp only [edist_zero_eq_enorm]
    rw [← integral_norm_eq_lintegral_enorm (ig n).aestronglyMeasurable,integral_prod _ (im n)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦
      Real.norm_of_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _))
  have a := ((lim.sub (tendsto_const_nhds (x := u))).norm).pow 2
  simp only [sub_self,norm_zero,zero_pow (show (2:ℕ) ≠ 0 by decide)] at a
  have l₀ : Tendsto L atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [S] using a)
  obtain ⟨k,hk,h⟩ := (tendstoInMeasure_of_tendsto_Lp l₀).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  have eq : ∀ᵐ x ∂μ, ∀ n, L n x = ∫ y, g n (x,y) ∂σ :=
    ae_all_iff.mpr (fun n ↦ (ig n).coeFn_toL1)
  filter_upwards [h,eq,Lp.coeFn_zero ℝ 1 μ] with x hx eqx z
  rw [z] at hx
  simpa only [eqx,g,Pi.zero_apply] using hx

#print axioms vertical_fiber_error_ae_subseq
end
end WassersteinHarmonicMapUniqueness
