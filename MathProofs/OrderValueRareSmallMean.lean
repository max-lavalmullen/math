import MathProofs.OrderValueRareScaledTransfer

namespace OrderValue
open MeasureTheory
noncomputable section

/-- Spikes with small mean cannot be near the worst retention, even when their height is low. -/
theorem rare_exact_small_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (iy : Integrable Y P)
    {a e : ℝ} (a0 : 0≤a) (e0 : 0<e) (e1 : e≤1)
    (small : a≤1-optRetain) :
    optRetain*rF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t=>max 1 t) ≤
      hF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t=>max 1 t) := by
  let X := rare a e a0 e0 e1
  let F := stop X
  let F0 := fun t : ℝ => max 0 t
  let G := integralStage P Y
  let Z := fun t : ℝ => max 1 t
  have eqF (s : ℝ) : F s=(1-e)*max 0 s+e*max (a/e) s :=
    (two_calc e 0 (a/e) s e0.le e1 le_rfl (div_nonneg a0 e0.le)).2
  have ax : e*(a/e)=a := mul_div_cancel₀ _ e0.ne'
  have up (s : ℝ) : F s≤F0 s+a := by
    have q : max (a/e) s ≤ a/e+max 0 s := max_le
      (le_add_of_nonneg_right (le_max_left _ _))
      (by linarith only [div_nonneg a0 e0.le,le_max_right (0:ℝ) s])
    have k := mul_le_mul_of_nonneg_left q e0.le
    rw [eqF]
    change _≤max 0 s+a
    nlinarith only [k,ax]
  have down (s : ℝ) : F0 s≤F s := by
    have q : max 0 s≤max (a/e) s := max_le_max (div_nonneg a0 e0.le) le_rfl
    have k := mul_le_mul_of_nonneg_left q e0.le
    rw [eqF]
    change max 0 s≤_
    nlinarith only [k]
  have zeroLip : stageLE F0 F0 0 := by
    intro s t d hd hst
    unfold F0
    exact max_le (by linarith only [le_max_left (0:ℝ) t,hd])
      (by linarith only [hst,le_max_right (0:ℝ) t])
  have zz : stageLE Z Z 0 := by
    intro s t d hd hst
    unfold Z
    exact max_le (by linarith only [le_max_left (1:ℝ) t,hd])
      (by linarith only [hst,le_max_right (1:ℝ) t])
  have gg : stageLE G G 0 := integral_stageLE P iy iy (by simp)
  have fx : stageLE F F0 a := by
    intro s t d hd hst
    linarith only [up s,zeroLip s t d hd hst]
  have xf : stageLE F0 F 0 := by
    intro s t d hd hst
    linarith only [zeroLip s t d hd hst,down t]
  have G1 : 1≤G 1 := by
    unfold G integralStage
    simpa using integral_mono (integrable_const (1:ℝ)) (integrable_stage_max P iy 1)
      (fun ω => le_max_right (Y ω) (1:ℝ))
  have G0 : 0≤G 0 := by
    unfold G integralStage
    exact integral_nonneg (fun ω => le_max_right (Y ω) 0)
  have h0 : hF F0 G Z=rF F0 G Z := by
    have n : 0≤(G 1+max 1 (G 0))/2 := by linarith only [G1,le_max_left (1:ℝ) (G 0)]
    simp only [hF,rF,avgF,pairF,F0,Z,max_self,max_eq_left (zero_le_one : (0:ℝ)≤1),max_eq_right (zero_le_one : (0:ℝ)≤1),
      max_eq_right ((zero_le_one : (0:ℝ)≤1).trans G1),max_eq_right G0,
      max_eq_right n,max_eq_right (show (0:ℝ)≤max 1 (G 0) by linarith only [le_max_left (1:ℝ) (G 0)]),
      show ((1:ℝ)+1)/2=1 by norm_num,show (G 0+G 0)/2=G 0 by ring]
    ring
  have hr := rare_revealed_one_le P Y iy a e a0 e0 e1
  change 1≤rF F G Z at hr
  have R := rF_le a0 le_rfl le_rfl fx gg zz
  have H := hF_le le_rfl le_rfl le_rfl xf gg zz
  rw [h0] at H
  have coeff : 0≤1-optRetain := sub_nonneg.mpr opt_retention_bounds.2
  have gap := mul_le_mul_of_nonneg_left hr coeff
  linarith only [R,H,gap,small]

#print axioms rare_exact_small_mean
end
end OrderValue
