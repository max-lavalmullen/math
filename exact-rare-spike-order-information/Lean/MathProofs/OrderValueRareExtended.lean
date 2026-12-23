import MathProofs.OrderValueRareInfimum
namespace OrderValue
noncomputable section

theorem rare_exact_extended (a q e : ℝ)
    (a0 : 0≤a) (a1 : a≤2/3) (q0 : 0≤q) (q1 : q≤1)
    (he : 0<e) (e1 : e≤a/2)
    (balance : (1-q)*a+q*(1+a/2)=1-a/2) :
    H3 (rare a e (by linarith) he (by linarith))
        (shoulder a q (by linarith) (by linarith) (by linarith)) counterZ=hLimit a q-e*hSlope a q ∧
    R3 (rare a e (by linarith) he (by linarith))
        (shoulder a q (by linarith) (by linarith) (by linarith)) counterZ=rLimit a q-e*rSlope a q := by
  let X := rare a e (by linarith) he (by linarith)
  let Y := shoulder a q (by linarith) (by linarith) (by linarith)
  let Z := counterZ
  change H3 X Y Z=_ ∧ R3 X Y Z=_
  have A : 0≤a := by linarith
  have Q : 0≤q := by linarith
  have Q1 : q≤1 := by linarith
  have E1 : e≤1 := by linarith
  have QB : q*a≤a := by simpa using mul_le_mul_of_nonneg_right Q1 A
  have Q0 : 0≤q*a := mul_nonneg Q A
  have EB : e*(1-a/2)≤e := by
    simpa using mul_le_mul_of_nonneg_left (show 1-a/2≤1 by linarith) he.le
  have EB0 : 0≤e*(1-a/2) := mul_nonneg he.le (by linarith)
  have EX : e*(a/e)=a := mul_div_cancel₀ _ he.ne'
  have spikeHigh : (2:ℝ)≤a/e := (le_div_iff₀ he).2 (by linarith only [a0,e1])
  have MX : mu X=a := by
    dsimp [X,rare]
    rw [(two_calc _ _ _ 0 _ _ _ _).1]
    linarith only [EX]
  have MY : mu Y=1-a/2 := by
    dsimp [Y,shoulder]
    exact ((two_calc _ _ _ 0 _ _ _ _).1).trans balance
  have MZ : mu Z=1 := by simp [Z,counterZ,mu]
  have SX (t : ℝ) (h0 : 0≤t) (h2 : t≤2) : stop X t=(1-e)*t+a := by
    dsimp [X,rare]
    rw [(two_calc _ _ _ t _ _ _ _).2,max_eq_right h0,max_eq_left (h2.trans spikeHigh),EX]
  have SZ (t : ℝ) : stop Z t=max 1 t := by simp [Z,counterZ,stop]
  have SY (t : ℝ) : stop Y t=(1-q)*max a t+q*max (1+a/2) t := by
    dsimp [Y,shoulder]
    exact (two_calc _ _ _ _ _ _ _ _).2
  have AYZ : after Y Z=1+q*a/2 := by
    rw [after,MZ,SY,max_eq_right (by linarith only [a1] : a≤1),
      max_eq_left (by linarith only [a0] : (1:ℝ)≤1+a/2)]
    ring
  have AZY : after Z Y=1 := by
    rw [after,MY,SZ,max_eq_left (by linarith only [a0] : 1-a/2≤1)]
  have AZX : after Z X=1 := by
    rw [after,MX,SZ,max_eq_left (by linarith only [a1] : a≤1)]
  have AXZ : after X Z=1+a-e := by
    rw [after,MZ,SX 1 (by norm_num) (by norm_num)]
    ring
  have AXY : after X Y=1+a/2-e*(1-a/2) := by
    rw [after,MY,SX _ (by linarith only [a1]) (by linarith only [a0])]
    ring
  have AYX : after Y X=1-a/2 := by
    rw [after,MX,SY,max_self,max_eq_left (by linarith only [a1] : a≤1+a/2)]
    exact balance
  unfold H3 R3 averageAfter
  rw [AYZ,AZY,AZX,AXZ,AXY,AYX]
  rw [SX _ (by linarith only [Q0]) (by linarith only [QB,a1]),
      SX _ (by linarith only [Q0]) (by linarith only [QB,a1]),
      SX 1 (by norm_num) (by norm_num), SY, SY, SY, SZ, SZ, SZ]
  rw [max_eq_right (by linarith only [a1,e1] : a≤(1+(1+a-e))/2),
      max_eq_left (by linarith only [he] : (1+(1+a-e))/2≤1+a/2),
      max_eq_right (by linarith only [a1] : a≤1),
      max_eq_left (by linarith only [a0] : (1:ℝ)≤1+a/2),
      max_eq_right (by linarith only [e1,a1] : a≤1+a-e),
      max_eq_right (by linarith only [a0,e1] : 1+a/2≤1+a-e),
      max_eq_left (by linarith only [EB0] : (1+a/2-e*(1-a/2)+(1-a/2))/2≤1),
      max_eq_right (by linarith only [a0,EB,e1] : (1:ℝ)≤1+a/2-e*(1-a/2)),
      max_eq_left (by linarith only [a0] : 1-a/2≤1)]
  unfold hSlope rSlope rLimit hLimit
  constructor <;> ring

#print axioms rare_exact_extended

lemma balancedMean_extended (q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    0 ≤ balancedMean q ∧ balancedMean q ≤ 2/3 ∧
    (1-q)*balancedMean q+q*(1+balancedMean q/2)=1-balancedMean q/2 := by
  have d : 0<3-q := by linarith only [q1]
  refine ⟨div_nonneg (by linarith only [q1]) d.le,(div_le_iff₀ d).mpr ?_,?_⟩
  · linarith only [q0]
  · unfold balancedMean
    field_simp [d.ne'] <;> ring

lemma ratio_limit_extended (q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    optRetain*rLimit (balancedMean q) q ≤ hLimit (balancedMean q) q := by
  have d : 0 < 6*(3-q) := by linarith only [q1]
  have H : 0 ≤ 2*optRetain-1 := by
    unfold optRetain
    linarith only [Real.sqrt_nonneg (102:ℝ)]
  have U : optRetain*ratD q ≤ ratN q := by
    linarith only [mul_nonneg H (sq_nonneg (q-optQ)),opt_retention_square q]
  -- The rational identities, unlike the old theorem's domain, hold whenever q ≠ 3.
  have Eq : hLimit (balancedMean q) q=ratN q/(6*(3-q)) ∧
      rLimit (balancedMean q) q=ratD q/(6*(3-q)) := by
    have dd : 3-q ≠ 0 := by linarith only [q1]
    unfold rLimit hLimit balancedMean ratN ratD
    constructor <;> field_simp [dd] <;> ring
  rw [Eq.1,Eq.2,←mul_div_assoc]
  exact div_le_div_of_nonneg_right U d.le

lemma slope_determinant_extended (a q : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 2/3)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    hSlope a q*rLimit a q + rLimit a q/20 ≤ rSlope a q*hLimit a q := by
  have qa : q*a≤a := by simpa using mul_le_mul_of_nonneg_right q1 a0
  have qa0 := mul_nonneg q0 a0
  have aq2 : (a*q)^2 ≤ a^2 := by
    have aq : a*q ≤ a := by simpa only [mul_comm] using qa
    have aq0 := mul_nonneg a0 q0
    nlinarith only [mul_le_mul aq aq aq0 a0]
  have aa : a*a ≤ 4/9 := by
    have P := mul_le_mul a1 a1 a0 (by norm_num : (0:ℝ) ≤ 2/3)
    linarith only [P]
  have aaq : a*a*q ≤ a*a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left q1 (mul_nonneg a0 a0)
  have aq' := mul_nonneg a0 (sq_nonneg q)
  unfold hSlope rSlope rLimit hLimit
  nlinarith only [qa,qa0,aq2,aa,aaq,aq',q0,a0,a1]

theorem rare_family_slack_extended (q e : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (he : 0 < e) (e1 : e ≤ balancedMean q/2) :
    let a := balancedMean q
    let X := rare a e (balancedMean_extended q q0 q1).1 he
      (by linarith only [e1,(balancedMean_extended q q0 q1).2.1])
    let Y := shoulder a q (balancedMean_extended q q0 q1).1 q0 q1
    optRetain*R3 X Y counterZ + e/20 ≤ H3 X Y counterZ := by
  dsimp only
  let a := balancedMean q
  obtain ⟨a0,a1,B⟩ := balancedMean_extended q q0 q1
  have a0' : 0 ≤ a := a0
  have a1' : a ≤ 2/3 := a1
  have B' : (1-q)*a+q*(1+a/2)=1-a/2 := B
  obtain ⟨HJ,RJ⟩ := rare_exact_extended a q e a0' a1' q0 q1 he e1 B'
  rw [HJ,RJ]
  have qa0 := mul_nonneg q0 a0'
  have qa : q*a≤a := by simpa using mul_le_mul_of_nonneg_right q1 a0'
  have RL : 1≤rLimit a q := by unfold rLimit hLimit; linarith only [a0',qa0]
  have R_slope : rSlope a q≤1 := by unfold rSlope; linarith only [qa]
  have eR : e*rSlope a q≤e := by simpa using mul_le_mul_of_nonneg_left R_slope he.le
  have posR : 0≤rLimit a q-e*rSlope a q := by linarith only [eR,e1,a1',RL]
  have S := mul_le_mul_of_nonneg_right (ratio_limit_extended q q0 q1) posR
  have T := mul_le_mul_of_nonneg_left (slope_determinant_extended a q a0' a1' q0 q1) he.le
  apply le_of_mul_le_mul_right _ (by linarith only [RL] : 0<rLimit a q)
  change _ * rLimit a q ≤ _
  nlinarith only [S,T]

/-- Extends the infimum result to all shoulder weights and all spikes of size at least two. -/
def balancedRatiosExtended : Set ℝ := {r | ∃ q e : ℝ,
  0 ≤ q ∧ q ≤ 1 ∧ 0 < e ∧ e ≤ balancedMean q/2 ∧
  r = (hLimit (balancedMean q) q - e*hSlope (balancedMean q) q) /
      (rLimit (balancedMean q) q - e*rSlope (balancedMean q) q)}

theorem balanced_ratios_extended_infimum :
    IsGLB balancedRatiosExtended optRetain ∧ optRetain ∉ balancedRatiosExtended := by
  have lower : ∀ r ∈ balancedRatiosExtended, optRetain < r := by
    rintro r ⟨q,e,q0,q1,he,e1,rfl⟩
    let a := balancedMean q
    obtain ⟨a0,a1,B⟩ := balancedMean_extended q q0 q1
    have a0' : 0 ≤ a := a0
    have a1' : a ≤ 2/3 := a1
    have qa0 := mul_nonneg q0 a0'
    have qa : q*a≤a := by simpa using mul_le_mul_of_nonneg_right q1 a0'
    have RL : 1≤rLimit a q := by unfold rLimit hLimit; linarith only [a0',qa0]
    have R_slope : rSlope a q≤1 := by unfold rSlope; linarith only [qa]
    have eR : e*rSlope a q≤e := by simpa using mul_le_mul_of_nonneg_left R_slope he.le
    have posR : 0<rLimit a q-e*rSlope a q := by linarith only [eR,e1,a1',RL]
    apply (lt_div_iff₀ posR).mpr
    have H := rare_family_slack_extended q e q0 q1 he e1
    dsimp only at H
    obtain ⟨hj,rj⟩ := rare_exact_extended a q e a0' a1' q0 q1 he e1 B
    rw [hj,rj] at H
    linarith only [H,he]
  have sub : balancedRatios ⊆ balancedRatiosExtended := by
    rintro r ⟨q,e,q0,q1,he,e1,rfl⟩
    have A := (balancedMean_props q q0 q1).1
    exact ⟨q,e,by linarith only [q0],by linarith only [q1],he,
      by linarith only [e1,A],rfl⟩
  refine ⟨⟨fun r hr => (lower r hr).le,fun b hb =>
    balanced_ratios_infimum_not_attained.1.2 ?_⟩,fun h => lt_irrefl _ (lower _ h)⟩
  exact fun r hr => hb (sub hr)

#print axioms balanced_ratios_extended_infimum

#print axioms ratio_limit_extended
#print axioms slope_determinant_extended
#print axioms rare_family_slack_extended
end
end OrderValue
