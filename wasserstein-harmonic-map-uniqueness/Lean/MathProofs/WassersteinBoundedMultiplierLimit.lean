import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A uniformly bounded continuous composition, multiplied by a fixed
square-integrable vector field, varies continuously in L². No finite-volume
or higher-integrability assumption on the vector field is required. -/
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem vectorLp_norm_sq_integral {F : X → H} (mF : MemLp F 2 μ) :
    ‖mF.toLp F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mF.coeFn_toLp] with x hx
  simp only [hx,real_inner_self_eq_norm_sq]

def boundedWeightedDifference {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (bφ : ∀ t, ‖φ t‖ ≤ C) (a b : Lp ℝ 2 μ) (G : Lp H 2 μ) :
    MemLp (fun x ↦ (φ (a x) - φ (b x)) • G x) 2 μ :=
  (Lp.memLp G).of_le_mul (c := 2*C)
    ((((hφ.comp_stronglyMeasurable (Lp.stronglyMeasurable a)).sub
      (hφ.comp_stronglyMeasurable (Lp.stronglyMeasurable b))).smul
        (Lp.stronglyMeasurable G)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le (φ (a x)) (φ (b x))).trans
          (by linarith only [bφ (a x),bφ (b x)])) (norm_nonneg _))

theorem bounded_weighted_difference_sq_tendsto {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (bφ : ∀ t, ‖φ t‖ ≤ C) {a : ℕ → Lp ℝ 2 μ} {b : Lp ℝ 2 μ}
    (lim : Tendsto a atTop (𝓝 b)) (G : Lp H 2 μ) :
    Tendsto (fun n ↦ ‖(boundedWeightedDifference hφ bφ (a n) b G).toLp _‖^2) atTop (𝓝 0) := by
  let F (n : ℕ) (x : X) := (φ (a n x) - φ (b x)) • G x
  have hf (n : ℕ) : MemLp (F n) 2 μ := boundedWeightedDifference hφ bφ (a n) b G
  have e (n : ℕ) := vectorLp_norm_sq_integral (hf n)
  change Tendsto (fun n ↦ ‖(hf n).toLp (F n)‖ ^ 2) atTop (𝓝 0)
  simp_rw [e]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have m := tendstoInMeasure_of_tendsto_Lp lim
  have ms : TendstoInMeasure μ (fun i x ↦ a (ns i) x) atTop (⇑b) :=
    fun ε hε ↦ (m ε hε).comp hns
  obtain ⟨ks,_,as⟩ := ms.exists_seq_tendsto_ae
  refine ⟨ks,?_⟩
  have I : Integrable (fun x ↦ ‖G x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have DD : Tendsto (fun n ↦ ∫ x, ‖F (ns (ks n)) x‖^2 ∂μ) atTop
      (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ (2*C)^2 * ‖G x‖^2)
    · intro n
      exact ((hf _).aestronglyMeasurable.norm.pow 2)
    · exact I.const_mul _
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      have P : ‖F (ns (ks n)) x‖ ≤ (2*C)*‖G x‖ := by
        rw [show F (ns (ks n)) x = (φ (a (ns (ks n)) x) - φ (b x)) • G x from rfl,norm_smul]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le (φ (a (ns (ks n)) x)) (φ (b x))).trans
            (by linarith only [bφ (a (ns (ks n)) x),bφ (b x)])) (norm_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) P 2
    · filter_upwards [as] with x hx
      have L := hφ.continuousAt.tendsto.comp hx
      have S := (L.sub (tendsto_const_nhds (x := φ (b x)))).smul (tendsto_const_nhds (x := G x))
      simpa [F] using S.norm.pow 2
  simpa only [integral_zero] using DD

theorem bounded_weighted_difference_tendsto {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (bφ : ∀ t, ‖φ t‖ ≤ C) {a : ℕ → Lp ℝ 2 μ} {b : Lp ℝ 2 μ}
    (lim : Tendsto a atTop (𝓝 b)) (G : Lp H 2 μ) :
    Tendsto (fun n ↦ (boundedWeightedDifference hφ bφ (a n) b G).toLp _) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have T := Real.continuous_sqrt.continuousAt.tendsto.comp
    (bounded_weighted_difference_sq_tendsto hφ bφ lim G)
  have hh := T.congr (fun n ↦ Real.sqrt_sq
    (norm_nonneg ((boundedWeightedDifference hφ bφ (a n) b G).toLp _)))
  simpa only [Real.sqrt_zero,dist_zero_right] using hh

#print axioms bounded_weighted_difference_tendsto
#print axioms vectorLp_norm_sq_integral
#print axioms bounded_weighted_difference_sq_tendsto
end
end WassersteinHarmonicMapUniqueness
