import MathProofs.SequentialBernoulliMoments

/-! Exact finite likelihood ratios against the fair-bit count measure. -/

open scoped BigOperators
open Set
noncomputable section
namespace MathProofs.SequentialRobustLearning

def fairCount (t k : ℕ) : ℝ := countLikelihood 0 t k true

def relativeCount (x : ℝ) (t k : ℕ) (s : Bool) : ℝ :=
  let y := if s then x else -x
  (1+y)^k * (1-y)^(t-k)

theorem fairCount_formula (t k : ℕ) (h : k ≤ t) :
    fairCount t k = (t.choose k : ℝ) * (1/2)^t := by
  unfold fairCount countLikelihood
  simp only [↓reduceIte, add_zero, show (1:ℝ) - 1/2 = 1/2 by norm_num]
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h]

theorem countLikelihood_eq_fair_mul_relative (x : ℝ) (t k : ℕ) (s : Bool)
    (h : k ≤ t) : countLikelihood x t k s = fairCount t k * relativeCount x t k s := by
  have ht : k+(t-k) = t := Nat.add_sub_of_le h
  rw [fairCount_formula t k h, ← ht, pow_add, ht]
  rcases s with _ | _
  · simp only [countLikelihood, relativeCount, Bool.false_eq_true, ↓reduceIte]
    rw [show (1:ℝ)-(1-x)/2=(1+x)/2 by ring,
      show (1:ℝ)+ -x=1-x by ring, show (1:ℝ)- -x=1+x by ring]
    simp only [div_pow, one_div, inv_pow]
    ring
  · simp only [countLikelihood, relativeCount, ↓reduceIte]
    rw [show (1:ℝ)-(1+x)/2=(1-x)/2 by ring]
    simp only [div_pow, one_div, inv_pow]
    ring

theorem relativeCount_eq_exp {x : ℝ} (hx : |x| < 1) (t k : ℕ) (h : k ≤ t) (s : Bool) :
    relativeCount x t k s =
      Real.exp ((t:ℝ)/2 * Real.log (1-x^2) +
        (if s then 1 else -1) * (2*(k:ℝ)-(t:ℝ)) *
          ((Real.log (1+x) - Real.log (1-x))/2)) := by
  have hx' := abs_lt.mp hx
  have hp : 0 < 1+x := by linarith
  have hm : 0 < 1-x := by linarith
  have hv : Real.log (1-x^2) = Real.log (1+x) + Real.log (1-x) := by
    rw [show (1:ℝ)-x^2=(1+x)*(1-x) by ring, Real.log_mul hp.ne' hm.ne']
  have hk : ((t-k : ℕ) : ℝ) = (t:ℝ)-(k:ℝ) := Nat.cast_sub h
  rcases s with _ | _
  · simp only [relativeCount, Bool.false_eq_true, ↓reduceIte, hv]
    rw [show (1:ℝ)+ -x=1-x by ring, show (1:ℝ)- -x=1+x by ring,
      show (t:ℝ)/2 * (Real.log (1+x) + Real.log (1-x)) +
          -1 * (2*(k:ℝ)-(t:ℝ)) * ((Real.log (1+x)-Real.log (1-x))/2) =
        (k:ℝ)*Real.log (1-x) + ((t-k : ℕ):ℝ)*Real.log (1+x) by rw [hk]; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hm, Real.exp_log hp]
  · simp only [relativeCount, ↓reduceIte, hv, one_mul]
    rw [show (t:ℝ)/2 * (Real.log (1+x) + Real.log (1-x)) +
          (2*(k:ℝ)-(t:ℝ)) * ((Real.log (1+x)-Real.log (1-x))/2) =
        (k:ℝ)*Real.log (1+x) + ((t-k : ℕ):ℝ)*Real.log (1-x) by rw [hk]; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp, Real.exp_log hm]

#print axioms countLikelihood_eq_fair_mul_relative
#print axioms relativeCount_eq_exp

end MathProofs.SequentialRobustLearning
