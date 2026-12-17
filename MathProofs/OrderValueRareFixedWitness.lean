import MathProofs.OrderValueRareInfimum

namespace OrderValue
noncomputable section

/-- An admissible two-atom witness at every spike probability in (0,1/100]. -/
theorem rare_fixed_probability_witness {e : ℝ} (e0 : 0<e) (e1 : e≤1/100) :
    ∃ (a : ℝ) (a0 : 0≤a), a≤1 ∧
      ∃ (Y : Law 2), mu Y≤1 ∧
        let X := rare a e a0 e0 (by linarith only [e1])
        0<rF (stop X) (stop Y) (fun t=>max 1 t) ∧
        hF (stop X) (stop Y) (fun t=>max 1 t) /
          rF (stop X) (stop Y) (fun t=>max 1 t) ≤ optRetain+e := by
  let q := optQ
  let a := balancedMean q
  obtain ⟨q0,q1⟩ := optQ_range
  obtain ⟨a0,a1,B⟩ := balancedMean_props q q0 q1
  have an : 0≤a := by linarith only [a0]
  let X := rare a e an e0 (by linarith only [e1])
  let Y := shoulder a q an (by linarith only [q0]) (by linarith only [q1])
  have MY : mu Y=1-a/2 := ((two_calc _ _ _ 0 _ _ _ _).1).trans B
  refine ⟨a,an,by linarith only [a1],Y,by linarith only [MY,an],?_⟩
  have zEq : stop counterZ = fun t=>max 1 t := by
    funext t
    simp [stop,counterZ]
  change 0<rF (stop X) (stop Y) (fun t=>max 1 t) ∧
    hF (stop X) (stop Y) (fun t=>max 1 t)/rF (stop X) (stop Y) (fun t=>max 1 t) ≤ optRetain+e
  rw [←zEq,hF_stop,rF_stop,hiddenThree_value,revealedThree_value]
  obtain ⟨H,R⟩ := rare_exact a q e a0 a1 q0 q1 e0 e1 B
  change H3 X Y counterZ=_ at H
  change R3 X Y counterZ=_ at R
  rw [H,R]
  obtain ⟨A,_C,D,_E,F,G,I⟩ := slope_box a q a0 a1 q0 q1
  have eR : e*rSlope a q≤e := by simpa using mul_le_mul_of_nonneg_left G e0.le
  have lower : 1≤rLimit a q-e*rSlope a q := by linarith only [eR,e1,A,I]
  have lower' : 0<rLimit a q-e*rSlope a q := by linarith only [lower]
  refine ⟨lower',(div_le_iff₀ lower').mpr ?_⟩
  have eρ : optRetain*rSlope a q≤1 := by
    simpa using mul_le_mul opt_retention_bounds.2 G (by linarith only [F]) (by norm_num : (0:ℝ)≤1)
  have M := mul_le_mul_of_nonneg_left eρ e0.le
  have N := mul_nonneg e0.le D
  have P := mul_le_mul_of_nonneg_left lower e0.le
  have eq : hLimit a q=optRetain*rLimit a q := ratio_optimum
  nlinarith only [M,N,P,eq]

#print axioms rare_fixed_probability_witness
end
end OrderValue
