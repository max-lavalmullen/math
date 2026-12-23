import MathProofs.OrderValueRareBalanceSlack
namespace OrderValue
noncomputable section

theorem rare_balance_quant_margin_box {p b g : ℝ}
    (p0 : 0≤p) (p1 : p≤1/3) (b0 : 7/10≤b) (b1 : b≤1) (g1 : g≤11/10) :
      2*(1-optRetain)*(g+2+b)+1/300≤balanceWeight p*optRetain*b := by
  let r := optRetain
  let k := 2*(1-r)
  let c := (1+p)/2+(1-p)
  let n := r*(1-p)+k*(6+p)/4
  have rootL : (10099/1000:ℝ)≤Real.sqrt 102 := by
    nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
  have rootU : Real.sqrt (102:ℝ)≤101/10 := by
    nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
  have rL : 957/1000≤r := by dsimp [r,optRetain]; linarith only [rootL]
  have rU : r≤958/1000 := by dsimp [r,optRetain]; linarith only [rootU]
  have r0 : 0<r := by linarith only [rL]
  have kL : 84/1000≤k := by dsimp [k]; linarith only [rU]
  have kU : k≤86/1000 := by dsimp [k]; linarith only [rL]
  have k0 : 0≤k := by linarith only [kL]
  have c0 : 0<c := by dsimp [c]; linarith only [p1]
  have cU : c≤3/2 := by dsimp [c]; linarith only [p0]
  have nL : (764/1000:ℝ)≤n := by
    have P := mul_le_mul (show (957/1000:ℝ)≤r from rL)
      (show (2/3:ℝ)≤1-p by linarith only [p1]) (by norm_num) r0.le
    have K := mul_le_mul kL (show (6:ℝ)≤6+p by linarith only [p0]) (by norm_num) k0
    dsimp [n]
    linarith only [P,K]
  have T1 : k*(g+2+b)≤(86/1000)*(41/10) := by
    have C : g+2+b≤41/10 := by linarith only [b1,g1]
    exact (mul_le_mul_of_nonneg_left C k0).trans
      (mul_le_mul_of_nonneg_right kU (by norm_num))
  have T2 : k*(g+2+b)*c≤(86/1000)*(41/10)*(3/2) :=
    (mul_le_mul_of_nonneg_right T1 c0.le).trans
      (mul_le_mul_of_nonneg_left cU (by norm_num))
  have T3 : (764/1000:ℝ)*(7/10)≤n*b :=
    mul_le_mul nL b0 (by norm_num) (by linarith only [nL])
  have target : (k*(g+2+b)+1/300)*c≤n*b := by
    linarith only [show (k*(g+2+b)+1/300)*c=k*(g+2+b)*c+c/300 by ring,T2,T3,cU]
  have W : balanceWeight p*r=n/c := by
    change (n/(r*c))*r=n/c
    field_simp [r0.ne',c0.ne']; ring
  rw [show 2*(1-optRetain)=k by rfl,show optRetain=r by rfl,W]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ c0).2 target

#print axioms rare_balance_quant_margin_box
end
end OrderValue
