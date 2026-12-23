import MathProofs.OrderValueRareOptimize
namespace OrderValue
noncomputable section

theorem slope_box (a q : ℝ)
    (a0 : (1/2:ℝ)≤a) (a1 : a≤3/5) (q0 : (1/5:ℝ)≤q) (q1 : q≤3/10) :
    (5/4:ℝ)≤hLimit a q ∧ rLimit a q≤3/2 ∧
    0≤hSlope a q ∧ hSlope a q≤1/2 ∧
    (3/5:ℝ)≤rSlope a q ∧ rSlope a q≤1 ∧ hLimit a q≤rLimit a q := by
  have A : 0≤a := by linarith
  have Q : 0≤q := by linarith
  have U := mul_nonneg A Q
  have V := mul_le_mul_of_nonneg_right q1 A
  unfold rLimit hLimit hSlope rSlope
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith only [a0,a1,q0,q1,U,V]

theorem opt_retention_bounds : 0≤optRetain ∧ optRetain≤1 := by
  have u : Real.sqrt (102:ℝ)≤52/5 := by nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
  unfold optRetain
  exact ⟨by linarith only [Real.sqrt_nonneg (102:ℝ)],by linarith only [u]⟩

theorem rare_family_lower (q e : ℝ) (q0 : (1/5:ℝ)≤q) (q1 : q≤3/10)
    (he : 0<e) (e1 : e≤1/100) :
    let a := balancedMean q
    let X := rare a e (by linarith only [(balancedMean_props q q0 q1).1]) he
      (by linarith only [e1])
    let Y := shoulder a q (by linarith only [(balancedMean_props q q0 q1).1])
      (by linarith only [q0]) (by linarith only [q1])
    optRetain * R3 X Y counterZ≤H3 X Y counterZ := by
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
  have sa : hSlope a q*rLimit a q≤3/4 := by
    have r1 := mul_le_mul E C RL.le (by norm_num : (0:ℝ)≤1/2)
    linarith only [r1]
  have sb : 3/4≤rSlope a q*hLimit a q := by
    have b1 := mul_le_mul F A (by norm_num : (0:ℝ)≤5/4) (by linarith only [F] : 0≤rSlope a q)
    linarith only [b1]
  apply le_of_mul_le_mul_right _ RL
  have S1 := mul_le_mul_of_nonneg_right h0 posR
  have T1 := mul_le_mul_of_nonneg_left (sa.trans sb) he.le
  nlinarith only [S1,T1]

theorem rare_family_approaches (ε : ℝ) (hε : 0<ε) :
    ∃ X Y : Law 2,
      0<R3 X Y counterZ ∧ H3 X Y counterZ<(optRetain+ε)*R3 X Y counterZ := by
  let q := optQ
  let a := balancedMean q
  let e := min (1/100:ℝ) (ε/2)
  have he : 0<e := lt_min (by norm_num) (by linarith only [hε])
  have e1 : e≤(1/100:ℝ) := min_le_left _ _
  have e2 : e≤ε/2 := min_le_right _ _
  obtain ⟨q0,q1⟩ := optQ_range
  obtain ⟨a0,a1,B⟩ := balancedMean_props q q0 q1
  have a0' : (1/2:ℝ)≤a := a0
  have a1' : a≤(3/5:ℝ) := a1
  let X := rare a e (by linarith only [a0']) he (by linarith only [e1])
  let Y := shoulder a q (by linarith only [a0']) (by linarith only [q0]) (by linarith only [q1])
  refine ⟨X,Y,?_⟩
  obtain ⟨S,T⟩ := rare_exact a q e a0' a1' q0 q1 he e1 B
  change H3 X Y counterZ = hLimit a q-e*hSlope a q at S
  change R3 X Y counterZ = rLimit a q-e*rSlope a q at T
  rw [S,T]
  obtain ⟨A,C,D,E,F,G,I⟩ := slope_box a q a0' a1' q0 q1
  have eR : e*rSlope a q≤e := by simpa using mul_le_mul_of_nonneg_left G he.le
  have bound : 1≤rLimit a q-e*rSlope a q := by linarith only [eR,e1,A,I]
  refine ⟨lt_of_lt_of_le (by norm_num) bound,?_⟩
  have eρ : optRetain*rSlope a q≤1 :=
    by simpa using mul_le_mul opt_retention_bounds.2 G (by linarith only [F]) (by norm_num : (0:ℝ)≤1)
  have D1 := mul_le_mul_of_nonneg_left eρ he.le
  have D2 := mul_nonneg he.le D
  have D3 := mul_le_mul_of_nonneg_left bound hε.le
  have H : hLimit a q=optRetain*rLimit a q := ratio_optimum
  nlinarith only [D1,D2,D3,H,e2,hε]

#print axioms rare_family_lower
#print axioms rare_family_approaches
end
end OrderValue
