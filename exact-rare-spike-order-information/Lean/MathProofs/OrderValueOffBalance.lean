import MathProofs.OrderValueRareExtended

namespace OrderValue
noncomputable section

def shoulderOff (l a q t : ℝ) := (1-q)*max l t+q*max (1+a/2) t

theorem offBalance_value (a l q : ℝ) (a0 : 0≤a) (a1 : a≤2/3) (l0 : 0≤l) (l1 : l≤1)
    (q0 : 0≤q) (q1 : q≤1) (b1 : shoulderOff l a q 0≤1) :
    let F := fun t => t+a
    let G := shoulderOff l a q
    let Z := fun t : ℝ => max 1 t
    let b := G 0
    let w := G a
    hF F G Z = hLimit a q+(max 1 ((b+a+w)/2)-1)/3 ∧
    rF F G Z = rLimit a q+(max 1 (b+a)+max 1 w-(2+a/2))/6 := by
  dsimp only
  have hi : (1:ℝ)≤1+a/2 := by linarith only [a0]
  have g1 : shoulderOff l a q 1 = 1+q*a/2 := by
    unfold shoulderOff
    rw [max_eq_right l1,max_eq_left hi]
    ring
  have gm : shoulderOff l a q ((1+(1+a))/2) = 1+a/2 := by
    rw [show (1+(1+a))/2=1+a/2 by ring]
    unfold shoulderOff
    rw [max_eq_right (l1.trans hi),max_self]
    ring
  have gu : shoulderOff l a q (1+a) = 1+a := by
    unfold shoulderOff
    rw [max_eq_right (by linarith only [l1,a0] : l≤1+a),
      max_eq_right (by linarith only [a0] : 1+a/2≤1+a)]
    ring
  unfold hF rF avgF pairF
  simp only [add_zero,zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),
    max_eq_left (by linarith only [a1] : a≤1),max_eq_left b1,g1,gm,gu]
  unfold rLimit hLimit
  constructor <;> ring

theorem offBalance_low_atom_cannot_hurt (q l : ℝ) (q0 : 0≤q) (q1 : q≤1)
    (l0 : 0≤l) (l1 : l≤1) (b1 : shoulderOff l (balancedMean q) q 0≤1) :
    let a := balancedMean q
    let F := fun t => t+a
    let G := shoulderOff l a q
    let Z := fun t : ℝ => max 1 t
    optRetain*rF F G Z ≤ hF F G Z := by
  dsimp only
  let a := balancedMean q
  let b := shoulderOff l a q 0
  let w := shoulderOff l a q a
  let b₀ := 1-a/2
  obtain ⟨a0,a1,B⟩ := balancedMean_extended q q0 q1
  have a0' : 0≤a := a0
  have a1' : a≤2/3 := a1
  have B' : (1-q)*a+q*(1+a/2)=b₀ := B
  obtain ⟨H,R⟩ := offBalance_value a l q a0' a1' l0 l1 q0 q1 b1
  rw [H,R]
  change optRetain*(rLimit a q+(max 1 (b+a)+max 1 w-(2+a/2))/6) ≤
    hLimit a q+(max 1 ((b+a+w)/2)-1)/3
  have Base := ratio_limit_extended q q0 q1
  change optRetain*rLimit a q ≤ hLimit a q at Base
  have eqb : b=(1-q)*l+q*(1+a/2) := by
    unfold b shoulderOff
    rw [max_eq_left l0,max_eq_left (by linarith only [a0'])]
  have eqw : w=(1-q)*max l a+q*(1+a/2) := by
    unfold w shoulderOff
    rw [max_eq_left (by linarith only [a1'] : a ≤ 1+a/2)]
  rcases le_total l a with lo | hi
  · have ew : w=b₀ := by rw [eqw,max_eq_right lo,B']
    have bb : b≤b₀ := by
      rw [eqb,←B']
      exact add_le_add_right (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr q1)) _
    have hh : max 1 ((b+a+w)/2)=1 := max_eq_left (by dsimp [b₀] at ew bb; linarith only [bb,ew])
    have wr : max 1 w=1 := max_eq_left (by dsimp [b₀] at ew; linarith only [ew,a0'])
    have rr : max 1 (b+a)≤1+a/2 := max_le (by linarith only [a0'])
      (by dsimp [b₀] at bb; linarith only [bb])
    have mon := mul_le_mul_of_nonneg_left
      (show rLimit a q+(max 1 (b+a)+max 1 w-(2+a/2))/6≤rLimit a q by linarith only [wr,rr])
      opt_retention_bounds.1
    linarith only [mon,Base,hh]
  · have ew : w=b := by rw [eqw,max_eq_left hi,eqb]
    have bb : b₀≤b := by
      rw [eqb,←B']
      exact add_le_add_right (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr q1)) _
    have hh : max 1 ((b+a+w)/2)=b+a/2 := by
      rw [max_eq_right (by dsimp [b₀] at bb; linarith only [bb,ew]),ew]; ring
    have wr : max 1 w=1 := max_eq_left (ew.trans_le b1)
    have rr : max 1 (b+a)=b+a := max_eq_right
      (by dsimp [b₀] at bb; linarith only [bb,a0'])
    have m := mul_le_mul_of_nonneg_right opt_retention_bounds.2 (sub_nonneg.mpr bb)
    dsimp [b₀] at m bb
    rw [hh,wr,rr]
    nlinarith only [Base,m,bb]

#print axioms offBalance_value
#print axioms offBalance_low_atom_cannot_hurt
end
end OrderValue
