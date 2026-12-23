import MathProofs.OrderValueShoulderIntegrable
namespace OrderValue
noncomputable section

/-- Uniform by trading limiting slack against the advantage of a full sure-stage shift. -/
lemma rare_balance_loss_quantitative {ρ weight b v e u H R He Re σ : ℝ}
    (rho0 : 0≤ρ) (rho1 : ρ≤1) (weight0 : 0≤weight) (weight1 : weight≤1)
    (eb0 : 0≤e*b) (u0 : 0≤u)
    (margin : 2*(1-ρ)*(2*v+1+b)+12*σ≤weight*ρ*b)
    (e0 : 0≤e)
    (limit : ρ*R+weight*ρ*u/12≤H)
    (loss : H-He+max 0 (e*b-u)/6≤R-Re)
    (cap : R-Re≤e*(2*v+1+b)/6) :
    ρ*Re+σ*e≤He := by
  let k := weight*ρ/12
  have k0 : 0≤k := div_nonneg (mul_nonneg weight0 rho0) (by norm_num)
  have k1 : k≤1/6 := by
    have h := mul_le_mul_of_nonneg_right weight1 rho0
    dsimp [k]
    linarith only [h,rho1]
  have total : k*(e*b)≤k*u+max 0 (e*b-u)/6 := by
    rcases le_total (e*b) u with h | h
    · exact (mul_le_mul_of_nonneg_left h k0).trans
        (le_add_of_nonneg_right (div_nonneg (le_max_left _ _) (by norm_num)))
    · rw [max_eq_right (sub_nonneg.mpr h)]
      have Q := mul_le_mul_of_nonneg_right k1 (sub_nonneg.mpr h)
      linarith only [Q]
  have mc := mul_le_mul_of_nonneg_right margin e0
  have cp := mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr rho1)
  dsimp [k] at total
  nlinarith only [total,mc,cp,loss,limit]

#print axioms rare_balance_loss_quantitative
end
end OrderValue
