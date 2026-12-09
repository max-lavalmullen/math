import MathProofs.BetaCentralLimits

/-! Exponential concentration for the exact central-level beta tail. -/
namespace BetaTails
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

theorem positive_interval_integral {w : ℝ → ℝ} {a b : ℝ}
    (hw : IntegrableOn w (Ioo a b)) (hn : ∀ y ∈ Ioo a b, 0 < w y) (hab : a < b) :
    0 < ∫ y in Ioo a b, w y := by
  have H : 0 ≤ᵐ[volume.restrict (Ioo a b)] w :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun y hy => (hn y hy).le)
  apply (integral_pos_iff_support_of_nonneg_ae H hw).2
  have hsub : Ioo a b ⊆ Function.support w := fun x hx => (hn x hx).ne'
  have hp : 0 < volume.restrict (Ioo a b) (Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hp.trans_le (measure_mono hsub)

theorem beta_central_density_tilt (A κ₁ κ₂ s : ℝ) :
    betaCentralDensity A κ₂ s = betaCentralDensity A κ₁ s * Real.exp (-(κ₂-κ₁)*s) := by
  rw [betaCentralDensity,betaCentralDensity,
    leftBranch_exponential_tilt A κ₁ κ₂ 0 s,rightBranch_exponential_tilt A κ₁ κ₂ 0 s,add_mul]

theorem beta_central_tail_bound {A z κ : ℝ} (hA : 0 < A) (hz : 0 < z) (hk : 1 ≤ κ) :
    let B := ∫ s in Ioo (z/4) (z/2), betaCentralDensity A 1 s
    let C := ∫ s in Ioi z, rightMeanBranchDensity A 1 0 s
    let r := (∫ s in Ioi z, rightMeanBranchDensity A κ 0 s) /
      (∫ s in Ioi (0:ℝ), betaCentralDensity A κ s)
    0 ≤ r ∧ r ≤ C/B * Real.exp (-(κ-1)*(z/2)) := by
  let U := Ioo (z/4) (z/2)
  let V := Ioi z
  let S := Ioi (0:ℝ)
  let B := ∫ s in U, betaCentralDensity A 1 s
  let C := ∫ s in V, rightMeanBranchDensity A 1 0 s
  let r := (∫ s in V, rightMeanBranchDensity A κ 0 s) /
      (∫ s in S, betaCentralDensity A κ s)
  change 0 ≤ r ∧ r ≤ C/B * Real.exp (-(κ-1)*(z/2))
  have hU : U ⊆ S := fun _ hu => (by linarith : 0 < z/4).trans hu.1
  have hV : V ⊆ S := fun _ hv => hz.trans hv
  have hk₀ := zero_lt_one.trans_le hk
  have hDi (k : ℝ) (h : 0 < k) : IntegrableOn (betaCentralDensity A k) S :=
    beta_central_density_integrable hA h
  have hRi (k : ℝ) (h : 0 < k) : IntegrableOn (rightMeanBranchDensity A k 0) S :=
    right_mean_branch_integrable hA h (by simpa using mul_pos hA h)
  have hB : 0 < B := positive_interval_integral ((hDi 1 zero_lt_one).mono_set hU)
    (fun _ hy => beta_central_density_pos hA (hU hy)) (by linarith)
  have hD : 0 < ∫ s in S, betaCentralDensity A κ s :=
    level_integral_pos (hDi κ hk₀) (fun _ hs => beta_central_density_pos hA hs)
  have hN : 0 ≤ ∫ s in V, rightMeanBranchDensity A κ 0 s :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hs => (rightBranch_pos hA (hV hs)).le)
  have hUp : (∫ s in V, rightMeanBranchDensity A κ 0 s) ≤ C*Real.exp (-(κ-1)*z) := by
    unfold C
    rw [← integral_mul_const]
    apply setIntegral_mono_on ((hRi κ hk₀).mono_set hV)
      (((hRi 1 zero_lt_one).mono_set hV).mul_const _) measurableSet_Ioi
    intro s hs
    rw [rightBranch_exponential_tilt A 1 κ 0 s]
    apply mul_le_mul_of_nonneg_left _ (rightBranch_pos hA (hV hs)).le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (show z < s from hs).le (by linarith))
  have hDown : B*Real.exp (-(κ-1)*(z/2)) ≤ ∫ s in S, betaCentralDensity A κ s := by
    apply le_trans ?_ (setIntegral_mono_set (hDi κ hk₀) ?_ (Eventually.of_forall hU))
    · unfold B
      rw [← integral_mul_const]
      apply setIntegral_mono_on (((hDi 1 zero_lt_one).mono_set hU).mul_const _)
        ((hDi κ hk₀).mono_set hU) measurableSet_Ioo
      intro s hs
      rw [beta_central_density_tilt A 1 κ s]
      apply mul_le_mul_of_nonneg_left _ (beta_central_density_pos hA (hU hs)).le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2.le (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (beta_central_density_pos hA hs).le
  refine ⟨div_nonneg hN hD.le,?_⟩
  have hBE := mul_pos hB (Real.exp_pos (-(κ-1)*(z/2)))
  have H := (div_le_div_of_nonneg_left hN hBE hDown).trans
    (div_le_div_of_nonneg_right hUp hBE.le)
  have he : Real.exp (-(κ-1)*z) =
      Real.exp (-(κ-1)*(z/2))*Real.exp (-(κ-1)*(z/2)) := by rw [← Real.exp_add]; congr 1; ring
  unfold r
  rw [he] at H
  convert H using 1
  field_simp [hB.ne',(Real.exp_pos _).ne']
  <;> ring

theorem beta_central_tail_tendsto_zero {A z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    Tendsto (fun κ =>
      (∫ s in Ioi z, rightMeanBranchDensity A κ 0 s) /
        (∫ s in Ioi (0:ℝ), betaCentralDensity A κ s)) atTop (𝓝 0) := by
  let B := ∫ s in Ioo (z/4) (z/2), betaCentralDensity A 1 s
  let C := ∫ s in Ioi z, rightMeanBranchDensity A 1 0 s
  have hbase : Tendsto (fun κ : ℝ => κ-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have h : Tendsto (fun κ : ℝ => (κ-1)*(-(z/2))) atTop atBot :=
    hbase.atTop_mul_const_of_neg (by linarith)
  have H : Tendsto (fun κ : ℝ => Real.exp (-(κ-1)*(z/2))) atTop (𝓝 0) := by
    apply (Real.tendsto_exp_atBot.comp h).congr'
    exact Eventually.of_forall (fun x => by change Real.exp ((x-1)*(-(z/2))) = _; congr 1; ring)
  have H' : Tendsto (fun κ : ℝ => C/B * Real.exp (-(κ-1)*(z/2))) atTop (𝓝 0) := by
    simpa using H.const_mul (C/B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H' ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with κ hk using (beta_central_tail_bound hA hz hk).1
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with κ hk using (beta_central_tail_bound hA hz hk).2

#print axioms beta_central_tail_bound
#print axioms beta_central_tail_tendsto_zero
end
end BetaTails
