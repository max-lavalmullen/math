import MathProofs.OrderValueRareQuantMargin
import MathProofs.OrderValueRareIntegralBalanceSlack
import MathProofs.OrderValueRareQuantFromSlack

namespace OrderValue
open MeasureTheory
noncomputable section

lemma balanceWeight_range {p : ℝ} (p0 : 0≤p) (p1 : p≤1) :
    0≤balanceWeight p ∧ balanceWeight p≤1 := by
  have r0 := opt_retention_bounds.1
  have r1 := opt_retention_bounds.2
  have rl := optRetain_ge_nineteen_twentieths
  let k := 2*(1-optRetain)
  have k0 : 0≤k := by dsimp [k]; linarith only [r1]
  have k1 : k≤1/10 := by dsimp [k]; linarith only [rl]
  have n := sub_nonneg.mpr p1
  have d : 0<optRetain*((1+p)/2+(1-p)) :=
    mul_pos (by linarith only [rl]) (by linarith only [p0,n])
  unfold balanceWeight
  change 0≤(optRetain*(1-p)+k*(6+p)/4)/(optRetain*((1+p)/2+(1-p))) ∧ _
  constructor
  · exact div_nonneg
      (add_nonneg (mul_nonneg r0 n) (div_nonneg (mul_nonneg k0 (by linarith only [p0])) (by norm_num))) d.le
  · apply (div_le_iff₀ d).2
    have a := mul_le_mul_of_nonneg_left (show 6+p≤(7:ℝ) by linarith only [p1]) k0
    have b := mul_le_mul_of_nonneg_left (show 1≤1+p by linarith only [p0]) r0
    linarith only [a,b,k1,rl]

/-- No finite spike beats the limiting constant within a fixed shoulder-parameter box. -/
theorem rare_finite_spike_quant_in_box {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hy : Measurable Y)
    (iy : Integrable Y P) (pos : ∀ ω, 0≤Y ω)
    {a e : ℝ} (a0 : 0≤a) (a1 : a≤1) (e0 : 0<e) (e1 : e≤1)
    (spike : 2*e≤a)
    (b0 : 7/10≤ integralStage P Y 0) (b1 : integralStage P Y 0≤1)
    (g1 : integralStage P Y 1≤11/10) (inside : integralStage P Y a < 1)
    (above : 1≤a+integralStage P Y 0-e*integralStage P Y 0)
    (pbox : let G := integralStage P Y
      let p := 2*(G 1+G (1+a)-2*G ((1+(1+a))/2))/a
      0≤p ∧ p≤1/3) :
    optRetain*rF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t=>max 1 t)+e/3600 ≤
      hF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t=>max 1 t) := by
  let G := integralStage P Y
  let p := 2*(G 1+G (1+a)-2*G ((1+(1+a))/2))/a
  change 0≤p ∧ p≤1/3 at pbox
  have ar : 0<a := by linarith only [e0,spike]
  have bh : 0<G 0 := by change 7/10≤G 0 at b0; linarith only [b0]
  have ah : 1<a+G 0 := by
    change 1≤a+G 0-e*G 0 at above
    linarith only [above,mul_pos e0 bh]
  have E := rare_limit_integral_balance_slack P Y hy iy pos b1 ar a1 inside ah
  have M := rare_balance_quant_margin_box pbox.1 pbox.2 b0 b1 g1
  have W := balanceWeight_range pbox.1 (by linarith only [pbox.2])
  have M' : 2*(1-optRetain)*(G 1+2+G 0)+12*(1/3600)≤balanceWeight p*optRetain*G 0 := by
    linarith only [M]
  rw [show e/3600=(1/3600)*e by ring]
  exact rare_finite_spike_quant_from_balance_slack P Y hy iy pos b1 a0 a1 e0 e1 spike above W.1 W.2 M' E

#print axioms rare_finite_spike_quant_in_box
end
end OrderValue
