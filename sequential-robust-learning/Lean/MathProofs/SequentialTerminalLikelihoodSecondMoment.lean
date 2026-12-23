import MathProofs.SequentialFairReference
import MathProofs.SequentialTerminalUniformRule

/-! Exact chi-square control of the normalized finite count experiment.
The bound is uniform at a fixed local strength x=c/√t. -/
open Set
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem fairCount_relative_square_sum (x : ℝ) (t : ℕ) (s : Bool) :
    (∑ k ∈ Finset.range (t+1), fairCount t k*(relativeCount x t k s)^2) =
      (1+x^2)^t := by
  let y := if s then x else -x
  let u := (1+y)^2/2
  let v := (1-y)^2/2
  have hy : y^2 = x^2 := by unfold y; split <;> ring
  have huv : u+v = 1+x^2 := by dsimp [u,v]; linarith only [hy]
  rw [←huv,add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  have hkt := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [fairCount_formula t k hkt,←Nat.add_sub_of_le hkt,pow_add,Nat.add_sub_of_le hkt]
  change (t.choose k:ℝ)*((1/2)^k*(1/2)^(t-k))*((1+y)^k*(1-y)^(t-k))^2 =
    u^k*v^(t-k)*(t.choose k:ℝ)
  have swap (z : ℝ) (n : ℕ) : (z^n)^2 = (z^2)^n := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm n 2]
  unfold u v
  rw [mul_pow,swap (1+y) k,swap (1-y) (t-k)]
  simp only [div_pow,one_div,inv_pow]
  ring

def terminalMarginalRatio (x : ℝ) (t k : ℕ) : ℝ :=
  (relativeCount x t k true+relativeCount x t k false)/2

theorem countProbability_eq_relative (x : ℝ) {t k : ℕ} (hk : k ≤ t) :
    countProbability x t k = fairCount t k*terminalMarginalRatio x t k := by
  unfold countProbability terminalMarginalRatio
  rw [countLikelihood_eq_fair_mul_relative _ _ _ true hk,
    countLikelihood_eq_fair_mul_relative _ _ _ false hk]
  ring

theorem terminalMarginalRatio_second_moment {x : ℝ} (t : ℕ) :
    (∑ k ∈ Finset.range (t+1), fairCount t k*(terminalMarginalRatio x t k)^2) ≤
      Real.exp ((t:ℝ)*x^2) := by
  calc
    _ ≤ ∑ k ∈ Finset.range (t+1), (fairCount t k*(relativeCount x t k true)^2+
        fairCount t k*(relativeCount x t k false)^2)/2 := by
      apply Finset.sum_le_sum
      intro k _
      have h : ((relativeCount x t k true+relativeCount x t k false)/2)^2 ≤
        ((relativeCount x t k true)^2+(relativeCount x t k false)^2)/2 := by
        nlinarith [sq_nonneg (relativeCount x t k true-relativeCount x t k false)]
      have H := mul_le_mul_of_nonneg_left h (fairCount_nonneg t k)
      change _ ≤ _
      convert H using 1 <;> (try unfold terminalMarginalRatio) <;> ring
    _ = (1+x^2)^t := by
      simp_rw [div_eq_mul_inv]
      rw [←Finset.sum_mul,Finset.sum_add_distrib,fairCount_relative_square_sum,
        fairCount_relative_square_sum]
      ring
    _ ≤ (Real.exp (x^2))^t := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [add_comm] using Real.add_one_le_exp (x^2)
    _ = _ := by rw [←Real.exp_nat_mul]

theorem terminal_expectation_square_le_fair_energy {x : ℝ} (t : ℕ) (d : ℕ → ℝ) :
    (∑ k ∈ Finset.range (t+1), countProbability x t k*d k)^2 ≤
      Real.exp ((t:ℝ)*x^2)*(∑ k ∈ Finset.range (t+1), fairCount t k*(d k)^2) := by
  let S := Finset.range (t+1)
  let f := fun k ↦ Real.sqrt (fairCount t k)*terminalMarginalRatio x t k
  let g := fun k ↦ Real.sqrt (fairCount t k)*d k
  have hFG (k : ℕ) (hk : k ∈ S) : f k*g k = countProbability x t k*d k := by
    have hK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [countProbability_eq_relative x hK]
    calc
      f k*g k = (Real.sqrt (fairCount t k))^2 * terminalMarginalRatio x t k * d k := by
        dsimp [f,g]; ring
      _ = _ := by rw [Real.sq_sqrt (fairCount_nonneg t k)]
  have hF (k : ℕ) : (f k)^2 = fairCount t k*(terminalMarginalRatio x t k)^2 := by
    dsimp [f]
    rw [mul_pow,Real.sq_sqrt (fairCount_nonneg t k)]
  have hG (k : ℕ) : (g k)^2 = fairCount t k*(d k)^2 := by
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (fairCount_nonneg t k)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq S f g
  simp_rw [hF,hG] at h
  rw [Finset.sum_congr rfl hFG] at h
  exact h.trans (mul_le_mul_of_nonneg_right (terminalMarginalRatio_second_moment t)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (fairCount_nonneg t k) (sq_nonneg _)))

#print axioms terminalMarginalRatio_second_moment
#print axioms terminal_expectation_square_le_fair_energy
end
end MathProofs.SequentialRobustLearning
