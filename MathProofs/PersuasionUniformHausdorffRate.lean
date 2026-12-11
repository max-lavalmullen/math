import MathProofs.PersuasionHorizonCertificate
import MathProofs.PersuasionGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The Hausdorff constants are chosen from the true cell before any
candidate or horizon is known. This quantifier order is required for a
search whose chosen candidate changes with the observed horizon. -/
namespace JointPriorBiasPersuasion
open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem uniform_certified_hausdorff_horizon_rate (μ : Measure E) [μ.IsAddHaarMeasure]
    {C : Set E} (hC : Convex ℝ C) (hfin : μ C≠∞)
    {z : E} {ρ D : ℝ} (hz : ball z ρ⊆C) (hρ : 0<ρ)
    (hD : 0≤D) (hdiam : ∀ x∈C, dist z x≤D)
    (hn : 0<Module.finrank ℝ E)
    (hball : 0<μ.real (ball (0:E) 1)) (hballf : μ (ball (0:E) 1)≠∞) :
    ∃ L>0, ∃ T₀ : ℕ, ∀ T≥T₀, ∀ Q⊆C,
      μ.real (C\Q) ≤ horizonRatio T^(Module.finrank ℝ E+1) →
      hausdorffDist C Q ≤
        L*(horizonRatio T)^(((Module.finrank ℝ E:ℝ)+1)/(Module.finrank ℝ E:ℝ)) := by
  let n := Module.finrank ℝ E
  let κ := ρ/(D+ρ)
  let b := μ.real (ball (0:E) 1)
  have hDr : 0<D+ρ := by linarith
  have hk : 0<κ := div_pos hρ hDr
  have hb : 0<b := hball
  let a : ℝ := 2/(κ^n*b)
  have ha : 0<a := by unfold a; positivity
  obtain ⟨T₀,hT₀⟩ := exists_nat_gt (a/(D+ρ)^n)
  refine ⟨a^((n:ℝ)⁻¹),Real.rpow_pos_of_pos ha _,T₀,fun T hT Q hQ hcert ↦ ?_⟩
  let v := horizonRatio T
  let ε := v^(n+1)
  let r := (a*ε)^((n:ℝ)⁻¹)
  have hv : 0<v := horizonRatio_positive T
  have hε : 0<ε := pow_pos hv _
  have hr : 0<r := Real.rpow_pos_of_pos (mul_pos ha hε) _
  have hpow : r^n=a*ε := Real.rpow_inv_natCast_pow (mul_nonneg ha.le hε.le) (Nat.ne_of_gt hn)
  have hvle : ε≤v := by
    change v^(n+1)≤v
    rw [pow_succ]
    exact mul_le_of_le_one_left hv.le (pow_le_one₀ hv.le (horizonRatio_le_one T))
  have ht : a/(D+ρ)^n ≤ ((T+1:ℕ):ℝ) := by
    have H : (T₀:ℝ)≤((T+1:ℕ):ℝ) := by exact_mod_cast (hT.trans (Nat.le_succ T))
    exact hT₀.le.trans H
  have hcap : r≤D+ρ := by
    have H := (div_le_iff₀ (pow_pos hDr n)).mp ht
    have hc : a*ε≤(D+ρ)^n := by
      apply (mul_le_mul_of_nonneg_left hvle ha.le).trans
      change a/((T+1:ℕ):ℝ)≤_
      apply (div_le_iff₀ (by positivity : 0<((T+1:ℕ):ℝ))).2
      simpa only [mul_comm] using H
    apply (le_of_pow_le_pow_left₀ (Nat.ne_of_gt hn) hDr.le)
    rwa [hpow]
  have hK : (κ*r)^n*b=2*ε := by
    rw [mul_pow,hpow]
    dsimp [a]
    field_simp [(pow_pos hk n).ne',hb.ne'] <;> ring
  have hf : μ (C\Q)≠∞ := ne_of_lt ((measure_mono diff_subset).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have hf' : ENNReal.ofReal ((κ*r)^n)*μ (ball (0:E) 1)≠∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hballf
  have hlt : μ (C\Q) < ENNReal.ofReal ((κ*r)^n)*μ (ball (0:E) 1) := by
    apply (ENNReal.toReal_lt_toReal hf hf').1
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hk.le hr.le) _)]
    change μ.real (C\Q)<(κ*r)^n*b
    rw [hK]
    exact hcert.trans_lt (by linarith)
  have H := certified_cell_hausdorff_le μ hC hQ hz hρ hdiam hr hcap hlt
  convert H using 1
  unfold r ε
  rw [Real.mul_rpow ha.le (pow_nonneg hv.le _),← Real.rpow_natCast_mul hv.le]
  congr 1
  simp [v,n,div_eq_mul_inv]

#print axioms uniform_certified_hausdorff_horizon_rate

end
end JointPriorBiasPersuasion
