import MathProofs.WassersteinExpandingCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Remove the target compact-support restriction for bounded smooth tests
with bounded derivative and compact source support. The weak functional
only needs integrability of the full phase direction. -/
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace H] [BorelSpace H]

set_option maxHeartbeats 1000000 in
theorem weak_form_extends_to_bounded_target {ρ : Measure (E × H)} {W : E × H → E × H}
    (hW : Integrable W ρ) {Ω : Set E}
    (hweak : ∀ χ : E × H → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Ω ×ˢ univ → (∫ z, fderiv ℝ χ z (W z) ∂ρ) = 0)
    {ψ : E × H → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (h0 : ∀ z : E × H, z.1 ∉ K → ψ z = 0)
    {B C : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ ψ z‖ ≤ C) :
    (∫ z, fderiv ℝ ψ z (W z) ∂ρ) = 0 := by
  obtain ⟨A,hA,hGrad⟩ := expandingTargetCutoff_gradient_bound H
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let r (n : ℕ) : ℝ := (n : ℝ)+1
  have r1 (n : ℕ) : 1 ≤ r n := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have r0 (n : ℕ) : 0 < r n := zero_lt_one.trans_le (r1 n)
  let χ (n : ℕ) := expandingTargetCutoff H (r n)
  let f (n : ℕ) (z : E × H) := χ n z.2 * ψ z
  have cχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := expandingTargetCutoff_smooth H (r n)
  have cf (n : ℕ) : ContDiff ℝ ∞ (f n) := ((cχ n).comp contDiff_snd).mul hψ
  have hsχ (n : ℕ) : HasCompactSupport (χ n) :=
    expandingTargetCutoff_compact H (r0 n).ne'
  have fSupport (n : ℕ) : tsupport (f n) ⊆ K ×ˢ tsupport (χ n) := by
    apply closure_minimal ?_ (hK.isClosed.prod (isClosed_tsupport _))
    intro z hz
    have h := Function.mem_support.mp hz
    constructor
    · by_contra hz'; exact h (by simp [f,h0 z hz'])
    · apply subset_closure
      exact Function.mem_support.mpr (fun hz' ↦ h (by simp [f,hz']))
  have fWeak (n : ℕ) : (∫ z, fderiv ℝ (f n) z (W z) ∂ρ) = 0 :=
    hweak (f n) (cf n)
      ((hK.prod (hsχ n)).of_isClosed_subset (isClosed_tsupport _) (fSupport n))
      ((fSupport n).trans (fun z hz ↦ ⟨hKΩ hz.1,mem_univ _⟩))
  have hEval : Continuous (fun p : (E × H →L[ℝ] ℝ) × (E × H) ↦ p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have Fm (n : ℕ) : AEStronglyMeasurable (fun z ↦ fderiv ℝ (f n) z (W z)) ρ :=
    hEval.comp_aestronglyMeasurable (((cf n).continuous_fderiv (by simp)).aestronglyMeasurable.prodMk
      hW.aestronglyMeasurable)
  have GradEq (n : ℕ) (z : E × H) :
      fderiv ℝ (f n) z (W z) =
        χ n z.2 * fderiv ℝ ψ z (W z) + ψ z * fderiv ℝ (χ n) z.2 (W z).2 := by
    have hA := ((cχ n).differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
    have hB := (hψ.differentiable (by simp) z).hasFDerivAt
    change (fderiv ℝ ((χ n ∘ Prod.snd) * ψ) z) (W z) = _
    rw [(hA.mul hB).fderiv]
    simp [smul_eq_mul,add_comm,mul_comm]
  have Dom (n : ℕ) : ∀ᵐ z ∂ρ, ‖fderiv ℝ (f n) z (W z)‖ ≤ (C+B*A)*‖W z‖ := by
    filter_upwards [] with z
    have cBound : ‖χ n z.2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (expandingTargetCutoff_atLeastZero H _ _)]
      exact expandingTargetCutoff_atMostOne H _ _
    have dCut : ‖fderiv ℝ (χ n) z.2‖ ≤ A :=
      (hGrad _ (r0 n) _).trans (div_le_self hA (r1 n))
    have hMain : ‖fderiv ℝ ψ z (W z)‖ ≤ C*‖W z‖ :=
      ((fderiv ℝ ψ z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))
    have hCut : ‖fderiv ℝ (χ n) z.2 (W z).2‖ ≤ A*‖W z‖ := by
      refine ((fderiv ℝ (χ n) z.2).le_opNorm _).trans ?_
      exact mul_le_mul dCut (norm_snd_le _) (norm_nonneg _) hA
    rw [GradEq]
    calc
      _ ≤ ‖χ n z.2 * fderiv ℝ ψ z (W z)‖ +
          ‖ψ z * fderiv ℝ (χ n) z.2 (W z).2‖ := norm_add_le _ _
      _ ≤ 1*(C*‖W z‖)+B*(A*‖W z‖) := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul cBound hMain (norm_nonneg _) zero_le_one)
          (mul_le_mul (hB z) hCut (norm_nonneg _) hB0)
      _ = _ := by ring
  have Lim : ∀ᵐ z ∂ρ, Tendsto (fun n ↦ fderiv ℝ (f n) z (W z)) atTop
      (𝓝 (fderiv ℝ ψ z (W z))) := by
    filter_upwards [] with z
    obtain ⟨N,hN⟩ := exists_nat_gt ‖z.2‖
    have E : (fun n ↦ fderiv ℝ (f n) z (W z)) =ᶠ[atTop] fun _ ↦ fderiv ℝ ψ z (W z) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hRadius : ‖z.2‖ < r n := by dsimp [r]; exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
      have C := (expandingTargetCutoff_eventually_one H hRadius).comp_tendsto (continuous_snd.tendsto z)
      have L : f n =ᶠ[𝓝 z] ψ := by
        filter_upwards [C] with y hy
        change χ n y.2 = 1 at hy
        simp [f,hy]
      rw [L.fderiv_eq]
    exact tendsto_const_nhds.congr' E.symm
  have T := tendsto_integral_of_dominated_convergence (fun z ↦ (C+B*A)*‖W z‖)
    Fm (hW.norm.const_mul _) Dom Lim
  simp only [fWeak] at T
  exact tendsto_nhds_unique T tendsto_const_nhds

#print axioms weak_form_extends_to_bounded_target
end
end WassersteinHarmonicMapUniqueness
