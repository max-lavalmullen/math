import MathProofs.WassersteinWeakTargetCutoff

/-! The exact weak chain rule under a smooth target map with bounded
derivative. The target truncations are removed using integrability, not
by assuming the target pullback preserves compact support. -/
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace H] [BorelSpace H]

theorem smooth_target_map_weak {ρ : Measure (E × H)} {W : E × H → E × H} (hW : Integrable W ρ)
    {Ω : Set E}
    (hweak : ∀ ψ : E × H → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω ×ˢ univ → (∫ z, fderiv ℝ ψ z (W z) ∂ρ) = 0)
    {Q : H → H} (hQ : ContDiff ℝ ∞ Q) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ Q y‖ ≤ M)
    {ψ : E × H → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hΩ : tsupport ψ ⊆ Ω ×ˢ univ) :
    (∫ z, fderiv ℝ ψ (z.1,Q z.2) ((W z).1, fderiv ℝ Q z.2 (W z).2) ∂ρ) = 0 := by
  let T (z : E × H) := (z.1,Q z.2)
  let D (z : E × H) := (fst ℝ E H).prod ((fderiv ℝ Q z.2).comp (snd ℝ E H))
  have cT : ContDiff ℝ ∞ T := contDiff_fst.prodMk (hQ.comp contDiff_snd)
  have dT (z : E × H) : HasFDerivAt T (D z) z := by
    have A : HasFDerivAt (fun p : E × H ↦ p.1) (fst ℝ E H) z := hasFDerivAt_fst
    have B : HasFDerivAt (fun p : E × H ↦ Q p.2)
        ((fderiv ℝ Q z.2).comp (snd ℝ E H)) z :=
      ((hQ.differentiable (by simp) z.2).hasFDerivAt).comp z hasFDerivAt_snd
    exact A.prodMk B
  have d (z : E × H) : fderiv ℝ (ψ ∘ T) z = (fderiv ℝ ψ (T z)).comp (D z) :=
    (((hψ.differentiable (by simp) (T z)).hasFDerivAt).comp z (dT z)).fderiv
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hψ.continuous
  obtain ⟨C,hC⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hψ.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hD (z : E × H) : ‖D z‖ ≤ 1+M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖(v.1,(fderiv ℝ Q z.2) v.2)‖ ≤ (1+M)*‖v‖
    rw [Prod.norm_def]
    apply max_le
    · calc
        _ ≤ ‖v‖ := norm_fst_le _
        _ ≤ _ := by nlinarith [norm_nonneg v, mul_nonneg hM0 (norm_nonneg v)]
    · calc
        _ ≤ ‖fderiv ℝ Q z.2‖*‖v.2‖ := (fderiv ℝ Q z.2).le_opNorm _
        _ ≤ M*‖v‖ :=
          mul_le_mul (hM _) (norm_snd_le _) (norm_nonneg _) hM0
        _ ≤ _ := by linarith [norm_nonneg v]
  have hBound (z : E × H) : ‖fderiv ℝ (ψ ∘ T) z‖ ≤ C*(1+M) := by
    rw [d]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hC _) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hC 0)))
  let K : Set E := Prod.fst '' tsupport ψ
  have Kc : IsCompact K := hc.image continuous_fst
  have KΩ : K ⊆ Ω := by
    rintro x ⟨y,hy,rfl⟩
    exact (hΩ hy).1
  have h0 (z : E × H) (hz : z.1 ∉ K) : (ψ ∘ T) z = 0 := by
    by_contra h
    exact hz ⟨T z, subset_closure (Function.mem_support.mpr h), rfl⟩
  have h := weak_form_extends_to_bounded_target hW hweak (hψ.comp cT) Kc KΩ
    h0 (fun z ↦ hB (T z)) hBound
  simp_rw [d] at h
  exact h

#print axioms smooth_target_map_weak
end
end WassersteinHarmonicMapUniqueness
