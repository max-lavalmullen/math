import MathProofs.SequentialGaussianFactoredSlope

open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1200000

theorem factoredSlope_kernel_tail_bound {b w u z : ℝ}
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w)
    (hu : u ∈ Icc 0 1) (hz : 0 ≤ z) :
    |realAppendixKernel 1 b b w u z| ≤ (4*z+3)*phi z := by
  let r := Real.exp (-(b*u*z))
  let ρ := (1-w)/w
  let k := ρ*Real.exp (b^2*u^2/2)
  let D := zeroRiskRatio r k
  let T := zeroRiskRatio r 0
  let N := 1+r^2
  have hu₀ : 0 ≤ u := hu.1
  have hb₀ : 0 ≤ b := hb.1
  have hφ₀ : 0 ≤ phi z := (phi_pos z).le
  have hρ : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
  have hρu : ρ ≤ 11/10 := (div_le_iff₀ hw.1).2 (by linarith only [hw₀])
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg hb.1 hu.1) hz))⟩
  have hk : 0 ≤ k := mul_nonneg hρ (Real.exp_nonneg _)
  have hN : 1 ≤ N := le_add_of_nonneg_right (sq_nonneg _)
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hden := zeroRiskRatio_den_pos hr.1 hk
  have hT₀ : 0 ≤ T := zeroRiskRatio_nonneg hr le_rfl
  have hT₁ : T ≤ 1 := by
    dsimp only [T,zeroRiskRatio]
    apply (div_le_iff₀ (zeroRiskRatio_den_pos hr.1 le_rfl)).mpr
    nlinarith only [sq_nonneg r]
  have hD₀ : 0 ≤ D := zeroRiskRatio_nonneg hr hk
  have hD₁ : D ≤ 1 := (zeroRiskRatio_mono hr.1 le_rfl hr.2 le_rfl hk).trans hT₁
  have hK : 0 ≤ k*r := mul_nonneg hk hr.1
  have hA₀ : 0 ≤ D*k*r/N := by positivity
  have hA₁ : D*k*r/N ≤ 1/2 := by
    calc
      _ ≤ D*k*r := div_le_self (by positivity) hN
      _ = (1-r^2)*(k*r)/(1+r^2+2*k*r) := by
        dsimp only [D,zeroRiskRatio]; ring
      _ ≤ 1/2 := (div_le_iff₀ hden).mpr (by
        nlinarith only [sq_nonneg r,mul_nonneg (sq_nonneg r) hK])
  have hZ₀ : 0 ≤ u*z*T := by positivity
  have hZ₁ : u*z*T ≤ z := by
    calc
      _ ≤ u*z := mul_le_of_le_one_right (mul_nonneg hu.1 hz) hT₁
      _ = z*u := mul_comm _ _
      _ ≤ z := mul_le_of_le_one_right hz hu.2
  have hbz : b*u^2 ≤ 9/4 := (mul_le_of_le_one_right hb.1
    (by simpa using pow_le_pow_left₀ hu.1 hu.2 2)).trans hb.2
  have hAbs : |u*z*T-b*u^2| ≤ z+9/4 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg hZ₀,abs_of_nonneg (by positivity : 0 ≤ b*u^2)]
                            exact add_le_add hZ₁ hbz)
  have hC₀ : 0 ≤ 4*r^2/N^2 := by positivity
  have hC₁ : 4*r^2/N^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hNpos)).mpr
    dsimp only [N]
    nlinarith only [sq_nonneg (1-r^2)]
  have hB₀ : 0 ≤ 4*u*z*r^2/N^2 := by positivity
  have hB₁ : 4*u*z*r^2/N^2 ≤ z := by
    rw [show 4*u*z*r^2/N^2 = (u*z)*(4*r^2/N^2) by ring]
    calc
      _ ≤ u*z := mul_le_of_le_one_right (mul_nonneg hu.1 hz) hC₁
      _ = z*u := mul_comm _ _
      _ ≤ z := mul_le_of_le_one_right hz hu.2
  have hA : |(u*z*T-b*u^2)*D*k*r/N| ≤ (z+9/4)/2 := by
    rw [show (u*z*T-b*u^2)*D*k*r/N = (u*z*T-b*u^2)*(D*k*r/N) by ring,
      abs_mul,abs_of_nonneg hA₀]
    convert mul_le_mul hAbs hA₁ hA₀ (by linarith only [hz]) using 1 <;> ring
  have hF : 0 ≤ 2*u*phi z*ρ*D := by positivity
  have hFu : 2*u*phi z*ρ*D ≤ (22/10)*phi z := by
    calc
      _ ≤ 2*u*phi z*ρ := mul_le_of_le_one_right (by positivity) hD₁
      _ = (2*ρ*u)*phi z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith only [hρu, mul_nonneg hρ (sub_nonneg.mpr hu.2)]) (phi_pos z).le
  rw [gaussian_contactSlope_kernel_factored (b := b) (z := z) hu.1 hw]
  change |(2*u*phi z*ρ*D)*((u*z*T-b*u^2)*D*k*r/N+4*u*z*r^2/N^2)| ≤ _
  rw [abs_mul,abs_of_nonneg hF]
  calc
    _ ≤ ((22/10)*phi z)*((z+9/4)/2+z) :=
      mul_le_mul hFu ((abs_add_le _ _).trans (add_le_add hA (by rwa [abs_of_nonneg hB₀])))
        (abs_nonneg _) (by positivity)
    _ = (((22/10)*((z+9/4)/2+z))*phi z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hz]) (phi_pos z).le

#print axioms factoredSlope_kernel_tail_bound

end
end MathProofs.SequentialRobustLearning
