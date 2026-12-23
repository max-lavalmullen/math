import MathProofs.OrderValueRareFamily

namespace OrderValue
noncomputable section

def balancedMean (q : ℝ) := 2*(1-q)/(3-q)
def optQ : ℝ := (23-2*Real.sqrt 102)/11
def optRetain : ℝ := (267+4*Real.sqrt 102)/321
def ratN (q : ℝ) := 24-11*q-q^2
def ratD (q : ℝ) := 25-11*q-2*q^2

theorem sqrt102_sq : (Real.sqrt (102:ℝ))^2=102 := Real.sq_sqrt (by norm_num)

theorem optQ_range : (1/5:ℝ)≤optQ ∧ optQ≤3/10 := by
  have a : 0≤Real.sqrt (102:ℝ) := Real.sqrt_nonneg _
  have b : (99/10:ℝ)≤Real.sqrt 102 := by nlinarith only [sqrt102_sq,a]
  have c : Real.sqrt (102:ℝ)≤52/5 := by nlinarith only [sqrt102_sq,a]
  unfold optQ
  constructor <;> linarith only [b,c]

theorem balancedMean_props (q : ℝ) (q0 : (1/5:ℝ)≤q) (q1 : q≤3/10) :
    (1/2:ℝ)≤balancedMean q ∧ balancedMean q≤3/5 ∧
    (1-q)*balancedMean q+q*(1+balancedMean q/2)=1-balancedMean q/2 := by
  have d : 0<3-q := by linarith
  refine ⟨(le_div_iff₀ d).2 ?_,(div_le_iff₀ d).2 ?_,?_⟩
  · linarith only [q1]
  · linarith only [q0]
  · unfold balancedMean
    field_simp [d.ne']
    <;> ring

theorem balanced_formula (q : ℝ) (q0 : (1/5:ℝ)≤q) (q1 : q≤3/10) :
    hLimit (balancedMean q) q=ratN q/(6*(3-q)) ∧
    rLimit (balancedMean q) q=ratD q/(6*(3-q)) := by
  have d : 3-q≠0 := by linarith
  unfold rLimit hLimit balancedMean ratN ratD
  constructor <;> field_simp [d] <;> ring

theorem opt_retention_square (q : ℝ) :
    ratN q-optRetain*ratD q=(2*optRetain-1)*(q-optQ)^2 := by
  unfold ratN ratD optRetain optQ
  ring_nf
  have s3 : (Real.sqrt (102:ℝ))^3=102*Real.sqrt 102 := by
    rw [pow_succ,sqrt102_sq]
  simp only [s3,sqrt102_sq]
  ring

theorem ratio_minimum (q : ℝ) (q0 : (1/5:ℝ)≤q) (q1 : q≤3/10) :
    optRetain≤hLimit (balancedMean q) q/rLimit (balancedMean q) q := by
  have R : 0<ratD q := by
    have C : q*q≤(3/10:ℝ)*q := mul_le_mul_of_nonneg_right q1 (by linarith)
    unfold ratD
    nlinarith only [C,q1]
  have D : 0<6*(3-q) := by linarith only [q1]
  have H : 0≤2*optRetain-1 := by
    unfold optRetain
    linarith only [Real.sqrt_nonneg (102:ℝ)]
  obtain ⟨A,B⟩ := balanced_formula q q0 q1
  have U : optRetain*ratD q≤ratN q := by
    have P := mul_nonneg H (sq_nonneg (q-optQ))
    linarith only [P,opt_retention_square q]
  rw [A,B]
  apply (le_div_iff₀ (div_pos R D)).2
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right U D.le

theorem ratio_optimum :
    hLimit (balancedMean optQ) optQ=optRetain*rLimit (balancedMean optQ) optQ := by
  have H : ratN optQ-optRetain*ratD optQ=0 := by
    simpa using opt_retention_square optQ
  obtain ⟨A,B⟩ := balanced_formula optQ optQ_range.1 optQ_range.2
  rw [A,B,←mul_div_assoc]
  exact congrArg (fun z : ℝ=>z/(6*(3-optQ))) (sub_eq_zero.mp H)

#print axioms optQ_range
#print axioms ratio_minimum
#print axioms ratio_optimum
end
end OrderValue
