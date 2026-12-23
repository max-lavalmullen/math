import MathProofs.PersuasionCertifiedHausdorffRate
import MathProofs.PersuasionChartMetricTransfer

/-! The learned-cell approximation is eventually strictly smaller than
the fixed reference erosion radius times the 1/T mixture weight. -/
namespace JointPriorBiasPersuasion
noncomputable section

theorem certified_rate_fits_one_over_horizon (d : ℕ) (hd : 0<d)
    (K c : ℝ) (hK : 0≤K) (hc : 0<c) :
    ∃ T₀ : ℕ, 1≤T₀ ∧ ∀ T≥T₀,
      K*(horizonRatio T)^(((d:ℝ)+1)/(d:ℝ))<c/(T:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((K/c)^d)
  refine ⟨N+1,by omega,fun T hT ↦ ?_⟩
  have hT' : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have hD : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  let v := horizonRatio T
  have hv : 0<v := horizonRatio_positive T
  have hv' : v≤(T:ℝ)⁻¹ := by
    unfold v horizonRatio
    exact (inv_le_inv₀ (by positivity) hT').2 (by exact_mod_cast Nat.le_succ T)
  let r := v^((d:ℝ)⁻¹)
  have hr : 0<r := Real.rpow_pos_of_pos hv _
  have hroot : r^d=v := Real.rpow_inv_natCast_pow hv.le (Nat.ne_of_gt hd)
  have hsmall : ((K/c)*r)^d < (1:ℝ)^d := by
    rw [mul_pow,hroot,one_pow]
    change (K/c)^d*((((T+1:ℕ):ℝ)))⁻¹<1
    rw [← div_eq_mul_inv]
    apply (div_lt_one (by positivity)).2
    have H : (N:ℝ)≤((T+1:ℕ):ℝ) := by exact_mod_cast (show N≤T+1 by omega)
    exact hN.trans_le H
  have hrootbound : (K/c)*r<1 := lt_of_pow_lt_pow_left₀ d (by norm_num) hsmall
  have hk : K*r<c := by
    rw [div_mul_eq_mul_div] at hrootbound
    exact (div_lt_one hc).1 hrootbound
  have hExp : ((d:ℝ)+1)/(d:ℝ)=1+(d:ℝ)⁻¹ := by field_simp [hD] <;> ring
  change K*v^(((d:ℝ)+1)/(d:ℝ))<_
  rw [hExp,Real.rpow_add hv,Real.rpow_one]
  calc
    _ = (K*r)*v := by unfold r; ring
    _ < c*v := mul_lt_mul_of_pos_right hk hv
    _ ≤ c/(T:ℝ) := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hv' hc.le

#print axioms certified_rate_fits_one_over_horizon

end
end JointPriorBiasPersuasion
