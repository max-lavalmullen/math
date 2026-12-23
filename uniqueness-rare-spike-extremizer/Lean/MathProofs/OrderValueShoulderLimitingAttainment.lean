import MathProofs.OrderValueShoulderSharpLimit
namespace OrderValue
noncomputable section

theorem shoulder_general_attains_in_limit :
    ∃ a l u q : ℝ, 0≤a ∧ a≤1 ∧ 0≤l ∧ l≤1 ∧ 1≤u ∧ 0≤q ∧ q≤1 ∧
      (1-q)*l+q*u≤1 ∧
      let F := fun t => t+a
      let G := shoulderGeneral l u q
      let Z := fun t : ℝ => max 1 t
      0<rF F G Z ∧ optRetain*rF F G Z=hF F G Z := by
  let q := optQ
  let a := balancedMean q
  let u := 1+a/2
  obtain ⟨q0,q1⟩ := optQ_range
  obtain ⟨a0,a1,B⟩ := balancedMean_props q q0 q1
  have a0' : 0≤a := by linarith only [a0]
  have a1' : a≤1 := by linarith only [a1]
  have q0' : 0≤q := by linarith only [q0]
  have q1' : q≤1 := by linarith only [q1]
  have b : (1-q)*a+q*u=1-a/2 := B
  have b1 : (1-q)*a+q*u≤1 := by linarith only [b,a0']
  have u1 : 1≤u := by dsimp [u]; linarith only [a0']
  refine ⟨a,a,u,q,a0',a1',a0',a1',u1,q0',q1',b1,?_⟩
  dsimp only
  have BG : shoulderOff a a q 0=1-a/2 := by
    unfold shoulderOff
    rw [max_eq_left a0',max_eq_left (by linarith only [a0'] : (0:ℝ)≤1+a/2)]
    exact B
  have WG : shoulderOff a a q a=1-a/2 := by
    unfold shoulderOff
    rw [max_self,max_eq_left (by linarith only [a1'] : a≤1+a/2)]
    exact B
  obtain ⟨H,R⟩ := offBalance_value a a q a0' (by linarith only [a1]) a0' a1' q0' q1'
    (BG.trans_le (by linarith only [a0']))
  change 0 < rF (fun t=>t+a) (shoulderOff a a q) (fun t=>max 1 t) ∧
    optRetain*rF (fun t=>t+a) (shoulderOff a a q) (fun t=>max 1 t) =
      hF (fun t=>t+a) (shoulderOff a a q) (fun t=>max 1 t)
  rw [H,R,BG,WG]
  rw [show (1-a/2+a+(1-a/2))/2=1 by ring,max_self,
    max_eq_right (by linarith only [a0'] : 1≤1-a/2+a),
    max_eq_left (by linarith only [a0'] : 1-a/2≤1)]
  have h : hLimit a q=optRetain*rLimit a q := ratio_optimum
  unfold rLimit hLimit at *
  have aq := mul_nonneg a0' q0'
  constructor <;> linarith only [h,a0',aq]

#print axioms shoulder_general_attains_in_limit
end
end OrderValue
