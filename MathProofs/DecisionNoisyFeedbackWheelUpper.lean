import MathProofs.DecisionNoisyFeedbackWheelLocal
namespace NoisyWheel
open Finset DecisionNoisyFeedback
noncomputable section
set_option maxHeartbeats 800000
def pureWheelScore (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)):ℝ :=
  ∑ i:Fin 10, ((wL i:ℝ)*payoff Q p (H i) (left i)+(wR i:ℝ)*payoff Q p (H i) (right i))
def pureBalancedScore (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)):ℝ :=
  ∑ i:Fin 10, (if i.val<5 then 3 else 4)*(payoff Q p (H i) (left i)+payoff Q p (H i) (right i))

theorem pure_wheel_upper (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)):pureWheelScore p≤2903/10 := by
  have B:=any_encoder_bound (label p.encoder)
  have B' : (score (label p.encoder):ℝ)≤2903 := by exact_mod_cast B
  apply (le_div_iff₀ (by norm_num:0<(10:ℝ))).2
  rw [mul_comm,pureWheelScore,mul_sum]
  calc
    _ ≤ ∑ i:Fin 10, (peak (wL i) (wR i) (label p.encoder (left i)) (label p.encoder (right i)):ℝ) := by
      apply sum_le_sum;intro i _
      have L:=pure_local_upper p i 0
      have R:=pure_local_upper p i 1
      have LL:=local_pay_integer p.encoder (p.feedback (H i)) (decAction p i) i 0
      have RR:=local_pay_integer p.encoder (p.feedback (H i)) (decAction p i) i 1
      simp only [if_true,show (1:Fin 2)≠0 by decide,if_false] at L R LL RR
      have A:=peak_bounds (wL i) (wR i) (label p.encoder (left i)) (label p.encoder (right i)) (p.feedback (H i)) (decAction p i)
      have A' : (weightedOutcome (wL i) (wR i) (label p.encoder (left i)) (label p.encoder (right i)) (p.feedback (H i)) (decAction p i):ℝ)≤(peak (wL i) (wR i) (label p.encoder (left i)) (label p.encoder (right i)):ℝ) := by exact_mod_cast A
      simp only [weightedOutcome,Nat.cast_add,Nat.cast_mul] at A'
      have WL:0≤(wL i:ℝ):=by positivity
      have WR:0≤(wR i:ℝ):=by positivity
      have AL:=mul_le_mul_of_nonneg_left L (by norm_num:0≤(10:ℝ))
      have AR:=mul_le_mul_of_nonneg_left R (by norm_num:0≤(10:ℝ))
      rw [LL] at AL
      rw [RR] at AR
      calc
        _ = (wL i:ℝ)*(10*payoff Q p (H i) (left i))+(wR i:ℝ)*(10*payoff Q p (H i) (right i)) := by ring
        _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left AL WL) (mul_le_mul_of_nonneg_left AR WR)).trans A' 
    _ = (score (label p.encoder):ℝ) := by
      unfold score
      exact (Nat.cast_sum _ _).symm
    _ ≤ 2903 := B'

theorem pure_balanced_upper (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)):pureBalancedScore p≤637/10 := by
  have B:=any_encoder_balanced_bound (label p.encoder)
  have B' : (balancedScore (label p.encoder):ℝ)≤637 := by exact_mod_cast B
  apply (le_div_iff₀ (by norm_num:0<(10:ℝ))).2
  rw [mul_comm,pureBalancedScore,mul_sum]
  calc
    _ ≤ ∑ i:Fin 10, (if i.val<5 then 3 else 4)*(peak 1 1 (label p.encoder (left i)) (label p.encoder (right i)):ℝ) := by
      apply sum_le_sum;intro i _
      have L:=pure_local_upper p i 0
      have R:=pure_local_upper p i 1
      have LL:=local_pay_integer p.encoder (p.feedback (H i)) (decAction p i) i 0
      have RR:=local_pay_integer p.encoder (p.feedback (H i)) (decAction p i) i 1
      simp only [if_true,show (1:Fin 2)≠0 by decide,if_false] at L R LL RR
      have A:=peak_bounds 1 1 (label p.encoder (left i)) (label p.encoder (right i)) (p.feedback (H i)) (decAction p i)
      have A' : (weightedOutcome 1 1 (label p.encoder (left i)) (label p.encoder (right i)) (p.feedback (H i)) (decAction p i):ℝ)≤(peak 1 1 (label p.encoder (left i)) (label p.encoder (right i)):ℝ) := by exact_mod_cast A
      simp only [weightedOutcome,Nat.cast_add,Nat.cast_mul,Nat.cast_one,one_mul] at A'
      have AE : 10*(payoff Q p (H i) (left i)+payoff Q p (H i) (right i))≤
          (peak 1 1 (label p.encoder (left i)) (label p.encoder (right i)):ℝ) := by linarith
      rw [←mul_assoc, mul_comm (10:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left AE (by split <;> norm_num)
    _ = (balancedScore (label p.encoder):ℝ) := by
      unfold balancedScore;push_cast
      apply sum_congr rfl;intro i _;split_ifs <;> norm_num
    _ ≤ 637 := B'


#print axioms pure_wheel_upper
#print axioms pure_balanced_upper
end
end NoisyWheel
