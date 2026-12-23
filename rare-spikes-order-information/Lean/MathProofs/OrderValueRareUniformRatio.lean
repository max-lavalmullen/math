import MathProofs.OrderValueRareUniformQuantIntegral

namespace OrderValue
open MeasureTheory
noncomputable section

/-- Normalized retention separates linearly from the sharp rare limit. -/
theorem rare_uniform_ratio_integrable :
    ∃ ε : ℝ, 0<ε ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
      (hy : Measurable Y) (iy : Integrable Y P) (pos : ∀ ω, 0≤Y ω)
      (b1 : integralStage P Y 0≤1) {a e : ℝ}
      (a0 : 0≤a) (a1 : a≤1) (e0 : 0<e) (e1 : e≤1), e≤ε →
      optRetain+e/10800 ≤
        hF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t=>max 1 t) /
        rF (stop (rare a e a0 e0 e1)) (integralStage P Y) (fun t=>max 1 t) := by
  obtain ⟨ε,ep,quant⟩ := rare_uniform_quant_integrable
  refine ⟨ε,ep,?_⟩
  intro Ω inst P prob Y hy iy pos b1 a e a0 a1 e0 e1 ee
  let L := rare a e a0 e0 e1
  let S := stop L
  let G := integralStage P Y
  let Z := fun t : ℝ=>max 1 t
  have iL : Integrable id (atomicMeasure L) := integrable_atomic L id
  have s0 : stageLE S S 0 := by
    change stageLE (stop L) (stop L) 0
    rw [←atomic_stage L]
    exact integral_stageLE _ iL iL (by simp)
  have g0 : stageLE G G 0 := integral_stageLE P iy iy (by simp)
  have sm : S 0=a := by
    change stop L 0=a
    exact (two_calc e 0 (a/e) 0 e0.le e1 le_rfl (div_nonneg a0 e0.le)).2.trans
      (by rw [max_self,max_eq_left (div_nonneg a0 e0.le),mul_zero,zero_add,mul_div_cancel₀ _ e0.ne'])
  have sbox (t : ℝ) (ht : 0≤t) : 0≤S t ∧ S t≤t+1 := by
    have T := s0 t 0 t ht (by simp)
    rw [sm] at T
    exact ⟨ht.trans (stop_ge_level L t),by linarith only [T,a1]⟩
  have gbox (t : ℝ) (ht : 0≤t) : 0≤G t ∧ G t≤t+1 := by
    have T := g0 t 0 t ht (by simp)
    exact ⟨integral_nonneg (fun ω=>ht.trans (le_max_right (Y ω) t)),by linarith only [T,b1]⟩
  have zbox (t : ℝ) (ht : 0≤t) : 0≤Z t ∧ Z t≤t+1 :=
    ⟨zero_le_one.trans (le_max_left _ _),max_le (by linarith only [ht]) (by linarith)⟩
  obtain ⟨_,_,_,upper⟩ := stage_triplet_box sbox gbox zbox
  have lower : 1≤rF S G Z := rare_revealed_one_le P Y iy a e a0 e0 e1
  have Q : optRetain*rF S G Z+e/3600≤hF S G Z := quant P Y hy iy pos b1 a0 a1 e0 e1 ee
  change optRetain+e/10800≤hF S G Z/rF S G Z
  apply (le_div_iff₀ (by linarith only [lower])).mpr
  have M := mul_le_mul_of_nonneg_left upper (div_nonneg e0.le (by norm_num : (0:ℝ)≤10800))
  nlinarith only [M,Q]

#print axioms rare_uniform_ratio_integrable
end
end OrderValue
