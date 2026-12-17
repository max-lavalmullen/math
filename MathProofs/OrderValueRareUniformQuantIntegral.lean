import MathProofs.OrderValueRareUniformQuantFinite

namespace OrderValue
open MeasureTheory
noncomputable section

/-- A single positive probability ceiling gives the exact limiting guarantee for
finite spikes against every nonnegative integrable shoulder with mean at most one. -/
theorem rare_uniform_quant_integrable :
    ∃ ε : ℝ, 0<ε ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
      (hy : Measurable Y) (iy : Integrable Y P) (pos : ∀ ω, 0≤Y ω)
      (b1 : integralStage P Y 0≤1) {a e : ℝ}
      (a0 : 0≤a) (a1 : a≤1) (e0 : 0<e) (e1 : e≤1), e≤ε →
        optRetain*rF (stop (rare a e a0 e0 e1)) (integralStage P Y)
          (fun t=>max 1 t)+e/3600 ≤
        hF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t=>max 1 t) := by
  obtain ⟨ε,ep,fin⟩ := rare_uniform_quant_finite
  refine ⟨ε,ep,?_⟩
  intro Ω inst P prob Y hy iy pos b1 a e a0 a1 e0 e1 ee
  let L := rare a e a0 e0 e1
  let S := stop L
  let G := integralStage P Y
  let Z := fun t : ℝ=>max 1 t
  change optRetain*rF S G Z+e/3600≤hF S G Z
  have iL : Integrable id (atomicMeasure L) := integrable_atomic L id
  have s0 : stageLE S S 0 := by
    change stageLE (stop L) (stop L) 0
    rw [←atomic_stage L]
    exact integral_stageLE _ iL iL (by simp)
  have z0 : stageLE Z Z 0 := by
    intro s t d d0 h
    unfold Z
    exact max_le (by linarith only [d0,le_max_left (1:ℝ) t])
      (by linarith only [h,le_max_right (1:ℝ) t])
  by_contra! bad
  let d := (optRetain*rF S G Z+e/3600-hF S G Z)/4
  have d0 : 0<d := div_pos (sub_pos.mpr bad) (by norm_num)
  obtain ⟨n,X,gx,xg⟩ := integral_stage_approx P Y hy iy pos d0
  have m := xg 0 0 0 le_rfl (by simp)
  rw [stop_zero_eq,add_zero] at m
  have mx : mu X≤1+d := by linarith only [m,b1]
  obtain ⟨T,mt,cap⟩ := cap_mean_uniform X d0.le mx
  have gt : stageLE G (stop T) (2*d) := by
    intro s t u u0 hu
    linarith only [gx s t u u0 hu,(cap t).2]
  have tg : stageLE (stop T) G d := by
    intro s t u u0 hu
    exact (cap s).1.trans (xg s t u u0 hu)
  have hr := rF_le le_rfl (mul_nonneg (by norm_num) d0.le) le_rfl s0 gt z0
  have hh := hF_le le_rfl d0.le le_rfl s0 tg z0
  have rf := mul_le_mul_of_nonneg_left hr opt_retention_bounds.1
  have hfin : optRetain*rF S (stop T) Z+e/3600≤hF S (stop T) Z := fin T mt a0 a1 e0 e1 ee
  have qd := mul_le_mul_of_nonneg_right opt_retention_bounds.2 d0.le
  change 0<(optRetain*rF S G Z+e/3600-hF S G Z)/4 at d0
  dsimp only [d] at rf hh qd
  nlinarith only [rf,hh,hfin,qd,d0]

#print axioms rare_uniform_quant_integrable
end
end OrderValue
