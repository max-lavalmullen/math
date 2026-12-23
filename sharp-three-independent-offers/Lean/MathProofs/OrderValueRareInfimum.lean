import MathProofs.OrderValueRareSharp
import MathProofs.OrderValueExactTransfer

namespace OrderValue
noncomputable section

/-- Strict quantitative separation from the limiting optimum at every positive spike probability. -/
theorem rare_family_linear_slack (q e : ℝ) (q0 : (1/5:ℝ)≤q) (q1 : q≤3/10)
    (he : 0<e) (e1 : e≤1/100) :
    let a := balancedMean q
    let X := rare a e (by linarith only [(balancedMean_props q q0 q1).1]) he
      (by linarith only [e1])
    let Y := shoulder a q (by linarith only [(balancedMean_props q q0 q1).1])
      (by linarith only [q0]) (by linarith only [q1])
    optRetain * R3 X Y counterZ + e/100 ≤ H3 X Y counterZ := by
  dsimp only
  let a := balancedMean q
  obtain ⟨a0,a1,B⟩ := balancedMean_props q q0 q1
  have a0' : (1/2:ℝ)≤a := a0
  have a1' : a≤(3/5:ℝ) := a1
  have B' : (1-q)*a+q*(1+a/2)=1-a/2 := B
  obtain ⟨S,T⟩ := rare_exact a q e a0' a1' q0 q1 he e1 B'
  rw [S,T]
  obtain ⟨A,C,D,E,F,G,I⟩ := slope_box a q a0' a1' q0 q1
  have RL : 0<rLimit a q := by linarith only [A,I]
  have posR : 0≤rLimit a q-e*rSlope a q := by
    have eR : e*rSlope a q≤e := by simpa using mul_le_mul_of_nonneg_left G he.le
    linarith only [eR,e1,A,I]
  have h0 : optRetain*rLimit a q≤hLimit a q := (le_div_iff₀ RL).mp (ratio_minimum q q0 q1)
  have small : hSlope a q ≤ 49/100 := by
    have qa := mul_le_mul q1 a1' (by linarith only [a0'] : 0 ≤ a)
      (by norm_num : (0:ℝ) ≤ 3/10)
    unfold hSlope
    linarith only [qa,q0]
  have sa : (hSlope a q+1/100)*rLimit a q≤3/4 := by
    have r1 := mul_le_mul (show hSlope a q+1/100≤1/2 by linarith only [small])
      C RL.le (by norm_num : (0:ℝ)≤1/2)
    linarith only [r1]
  have sb : 3/4≤rSlope a q*hLimit a q := by
    have b1 := mul_le_mul F A (by norm_num : (0:ℝ)≤5/4) (by linarith only [F] : 0≤rSlope a q)
    linarith only [b1]
  apply le_of_mul_le_mul_right _ RL
  have S1 := mul_le_mul_of_nonneg_right h0 posR
  have T1 := mul_le_mul_of_nonneg_left (sa.trans sb) he.le
  nlinarith only [S1,T1]

theorem rare_limit_strictly_beats_explicit_witness :
    optRetain < (338876/353833 : ℝ) := by
  have hs : Real.sqrt (102:ℝ)<101/10 := by
    nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
  unfold optRetain
  linarith only [hs]

theorem no_finite_guarantee_above_rare_limit {ρ : ℝ} (hρ : optRetain < ρ) :
    ∃ X Y : Law 2, ∃ Z : Law 1,
      0 < value (revealedThreeTree X Y Z) ∧
      ∀ v, PolicyValue (hiddenThreeTree X Y Z) v →
        v < ρ*value (revealedThreeTree X Y Z) := by
  obtain ⟨X,Y,hR,h⟩ := rare_family_approaches (ρ-optRetain) (sub_pos.mpr hρ)
  have h' : H3 X Y counterZ < ρ*R3 X Y counterZ := by
    simpa only [add_sub_cancel] using h
  refine ⟨X,Y,counterZ,by simpa only [revealedThree_value] using hR, ?_⟩
  intro v hv
  refine (value_dominates hv).trans_lt ?_
  simpa only [revealedThree_value,hiddenThree_value] using h'

open MeasureTheory in
theorem no_integrable_guarantee_above_rare_limit {ρ : ℝ} (hρ : optRetain < ρ) :
    ∃ P Q S : Measure ℝ, ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (_ : IsProbabilityMeasure S), Measurable nonnegId ∧
        Integrable nonnegId P ∧ Integrable nonnegId Q ∧ Integrable nonnegId S ∧
        (∀ x, 0 ≤ nonnegId x) ∧
        0 < rF (integralStage P nonnegId) (integralStage Q nonnegId) (integralStage S nonnegId) ∧
        hF (integralStage P nonnegId) (integralStage Q nonnegId) (integralStage S nonnegId) <
        ρ * rF (integralStage P nonnegId) (integralStage Q nonnegId) (integralStage S nonnegId) := by
  obtain ⟨X,Y,hR,h⟩ := rare_family_approaches (ρ-optRetain) (sub_pos.mpr hρ)
  refine ⟨atomicMeasure X,atomicMeasure Y,atomicMeasure counterZ,
    inferInstance,inferInstance,inferInstance,measurable_id.max measurable_const,
    integrable_atomic X _,integrable_atomic Y _,integrable_atomic counterZ _,
    fun x => le_max_right _ _,?_⟩
  simp only [atomic_nonnegId_stage,hF_stop,rF_stop,hiddenThree_value,revealedThree_value]
  exact ⟨hR,by simpa only [add_sub_cancel] using h⟩

/-- Finite-e ratios in the balanced shoulder family, written using its exact evaluation. -/
def balancedRatios : Set ℝ := {r | ∃ q e : ℝ,
  (1/5:ℝ) ≤ q ∧ q ≤ 3/10 ∧ 0 < e ∧ e ≤ 1/100 ∧
  r = (hLimit (balancedMean q) q - e*hSlope (balancedMean q) q) /
      (rLimit (balancedMean q) q - e*rSlope (balancedMean q) q)}

theorem balanced_ratios_infimum_not_attained :
    IsGLB balancedRatios optRetain ∧ optRetain ∉ balancedRatios := by
  have aux (q e : ℝ) (q0 : (1/5:ℝ)≤q) (q1 : q≤3/10) (he : 0<e) (e1 : e≤1/100) :
      let a := balancedMean q
      0 < rLimit a q-e*rSlope a q ∧
        optRetain < (hLimit a q-e*hSlope a q)/(rLimit a q-e*rSlope a q) := by
    dsimp only
    let a := balancedMean q
    obtain ⟨a0,a1,B⟩ := balancedMean_props q q0 q1
    have a0' : (1/2:ℝ) ≤ a := a0
    have a1' : a ≤ (3/5:ℝ) := a1
    obtain ⟨A,_C,_D,_E,_F,G,I⟩ := slope_box a q a0' a1' q0 q1
    have eR : e*rSlope a q≤e := by simpa using mul_le_mul_of_nonneg_left G he.le
    have R : 0 < rLimit a q-e*rSlope a q := by linarith only [eR,e1,A,I]
    refine ⟨R,(lt_div_iff₀ R).mpr ?_⟩
    have S := rare_family_linear_slack q e q0 q1 he e1
    dsimp only at S
    obtain ⟨H,V⟩ := rare_exact a q e a0' a1' q0 q1 he e1 B
    rw [H,V] at S
    linarith only [S,he]
  have lower : ∀ r ∈ balancedRatios, optRetain < r := by
    rintro r ⟨q,e,q0,q1,he,e1,rfl⟩
    exact (aux q e q0 q1 he e1).2
  refine ⟨⟨fun r hr => (lower r hr).le,?_⟩,fun h => lt_irrefl _ (lower _ h)⟩
  intro ρ hρ
  by_contra! high
  let q := optQ
  let a := balancedMean q
  let e := min (1/100:ℝ) ((ρ-optRetain)/2)
  have he : 0<e := lt_min (by norm_num) (by linarith only [high])
  have e1 : e≤(1/100:ℝ) := min_le_left _ _
  have e2 : e≤(ρ-optRetain)/2 := min_le_right _ _
  obtain ⟨q0,q1⟩ := optQ_range
  obtain ⟨a0,a1,_B⟩ := balancedMean_props q q0 q1
  obtain ⟨A,_C,D,_E,F,G,I⟩ := slope_box a q a0 a1 q0 q1
  let r := (hLimit a q-e*hSlope a q)/(rLimit a q-e*rSlope a q)
  have m : r ∈ balancedRatios := ⟨q,e,q0,q1,he,e1,rfl⟩
  have eR : e*rSlope a q≤e := by simpa using mul_le_mul_of_nonneg_left G he.le
  have bound : 1≤rLimit a q-e*rSlope a q := by linarith only [eR,e1,A,I]
  have H : hLimit a q=optRetain*rLimit a q := ratio_optimum
  have eρ : optRetain*rSlope a q≤1 :=
    by simpa using mul_le_mul opt_retention_bounds.2 G (by linarith only [F]) (by norm_num : (0:ℝ)≤1)
  have D1 := mul_le_mul_of_nonneg_left eρ he.le
  have D2 := mul_nonneg he.le D
  have D3 := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr high.le)
  have small : r < ρ := (div_lt_iff₀ (by linarith only [bound])).mpr (by
    nlinarith only [H,D1,D2,D3,e2,high])
  exact (not_lt_of_ge (hρ m)) small

#print axioms balanced_ratios_infimum_not_attained

#print axioms rare_family_linear_slack
#print axioms rare_limit_strictly_beats_explicit_witness
#print axioms no_finite_guarantee_above_rare_limit
#print axioms no_integrable_guarantee_above_rare_limit
end
end OrderValue
