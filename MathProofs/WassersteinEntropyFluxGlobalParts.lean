import MathProofs.WassersteinHeatEntropyTargetParts
import MathProofs.WassersteinEntropyCutoffLimit

/-! Target entropy integration by parts with the cutoff removed through
the actual growing smooth cutoffs. This lemma is conditional only on
the analytic integrability of its three whole-space expressions. -/
open ContinuousLinearMap MeasureTheory Filter Set
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem entropy_multiplier_target_parts_uncut {q : ℕ} (j : Fin q)
    {ρ J ρlog' J' : HeatCoord q → ℝ}
    (hρ : ∀ z, 0 < ρ z)
    (hdρ : ∀ z, HasDerivAt (fun u ↦ Real.log (ρ (Function.update z j u))) (ρlog' z) (z j))
    (hdJ : ∀ z, HasDerivAt (fun u ↦ J (Function.update z j u)) (J' z) (z j))
    (IF : Integrable (fun z ↦ (1+Real.log (ρ z))*(-J' z)) volume)
    (IG : Integrable (fun z ↦ ρlog' z*J z) volume)
    (IH : Integrable (fun z ↦ (1+Real.log (ρ z))*J z) volume) :
    (∫ z, (1+Real.log (ρ z))*(-J' z)) = ∫ z, ρlog' z*J z := by
  let F (z : HeatCoord q) := (1+Real.log (ρ z))*(-J' z)
  let G (z : HeatCoord q) := ρlog' z*J z
  let H (z : HeatCoord q) := (1+Real.log (ρ z))*J z
  let e : HeatCoord q := Pi.single j 1
  apply entropy_target_distribution_remove_cutoff e IF IG IH
  intro n
  let χ : HeatCoord q → ℝ := entropyTargetCutoff n
  let D (z : HeatCoord q) := fderiv ℝ χ z e
  have sm : ContDiff ℝ ∞ χ := expandingTargetCutoff_smooth _ _
  have cm : Continuous χ := sm.continuous
  have dc : Continuous D := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
    (sm.continuous_fderiv (by simp))
  have dk : HasCompactSupport D := (expandingTargetCutoff_compact _ (by positivity : ((n:ℝ)+1) ≠ 0)).fderiv_apply ℝ e
  obtain ⟨C,hC⟩ := dk.exists_bound_of_continuous dc
  have iχ {g : HeatCoord q → ℝ} (h : Integrable g volume) : Integrable (fun z ↦ χ z*g z) volume := by
    apply h.norm.mono' (cm.aestronglyMeasurable.mul h.aestronglyMeasurable)
    exact Eventually.of_forall fun z ↦ by
      change ‖χ z*g z‖ ≤ ‖g z‖
      have H : 0 ≤ χ z := expandingTargetCutoff_atLeastZero _ _ _
      rw [norm_mul,Real.norm_eq_abs (χ z),abs_of_nonneg H]
      exact mul_le_of_le_one_left (norm_nonneg _) (expandingTargetCutoff_atMostOne _ _ _)
  have iDH : Integrable (fun z ↦ D z*H z) volume := by
    apply (IH.norm.const_mul C).mono' (dc.aestronglyMeasurable.mul IH.aestronglyMeasurable)
    exact Eventually.of_forall fun z ↦ by
      change ‖D z*H z‖ ≤ C*‖H z‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have I₁ : Integrable (fun z ↦ (χ z*ρlog' z + D z*(1+Real.log (ρ z)))*J z) volume :=
    ((iχ IG).add iDH).congr (Eventually.of_forall fun z ↦ by dsimp [G,H]; ring)
  have I₂ : Integrable (fun z ↦ χ z*(1+Real.log (ρ z))*J' z) volume :=
    (iχ IF).neg.congr (Eventually.of_forall fun z ↦ by dsimp [F]; ring)
  have I₃ : Integrable (fun z ↦ χ z*(1+Real.log (ρ z))*J z) volume :=
    (iχ IH).congr (Eventually.of_forall fun z ↦ by dsimp [H]; ring)
  have M := entropy_multiplier_target_parts j hρ hdρ hdJ (sm.differentiable (by simp)) I₁ I₂ I₃
  have L : (∫ z, χ z * F z) = ∫ z, χ z*(1+Real.log (ρ z))*(-J' z) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by dsimp [F]; ring
  have R : (∫ z, (χ z*ρlog' z + D z*(1+Real.log (ρ z)))*J z) =
      (∫ z, χ z*G z)+(∫ z, D z*H z) := by
    calc
      _ = ∫ z, χ z*G z+D z*H z := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z ↦ by dsimp [G,H]; ring
      _ = _ := integral_add (iχ IG) iDH
  exact L.trans (M.trans R)

#print axioms entropy_multiplier_target_parts_uncut
end
end WassersteinHarmonicMapUniqueness
