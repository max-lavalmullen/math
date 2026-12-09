import Mathlib
import MathProofs.BetaBranches
import MathProofs.BetaKernelDefinition

/-!
# Beta tails and the equal-stakes binomial inequality
Private work in progress. Do not treat this file as certification of the paper.
-/

open scoped BigOperators
open MeasureTheory Set

namespace BetaTails

noncomputable def betaCDF (a b x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..x, betaKernel a b y) /
    (∫ y in (0 : ℝ)..1, betaKernel a b y)

theorem betaKernel_reflect (a b x : ℝ) : betaKernel a b (1-x) = betaKernel b a x := by
  simp [betaKernel, mul_comm]

theorem betaKernel_integrable_left {a b : ℝ} (ha : 0 < a) :
    IntervalIntegrable (betaKernel a b) volume 0 (1/2) := by
  unfold betaKernel
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at hx
    exact (continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (by linarith [hx.2] : 1-x ≠ 0))

theorem betaKernel_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (betaKernel a b) volume 0 1 := by
  refine (betaKernel_integrable_left (b := b) ha).trans ?_
  have h := ((betaKernel_integrable_left (b := a) hb).comp_sub_left 1).symm
  simpa only [betaKernel_reflect, sub_zero, show (1 : ℝ) - (1/2) = 1/2 by norm_num] using h

theorem betaNormalizer_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < ∫ y in (0 : ℝ)..1, betaKernel a b y := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (betaKernel_integrable ha hb) _ zero_lt_one
  intro y hy
  exact mul_pos (Real.rpow_pos_of_pos hy.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _)

theorem betaCDF_reflection {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    betaCDF a b x + betaCDF b a (1-x) = 1 := by
  let I := ∫ y in (0 : ℝ)..1, betaKernel a b y
  have hI : I ≠ 0 := (betaNormalizer_pos ha hb).ne'
  have htotal := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := 1) (betaKernel a b) (1 : ℝ)
  have hrest := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := 1-x) (betaKernel a b) (1 : ℝ)
  simp only [betaKernel_reflect, sub_self, sub_zero] at htotal
  simp only [betaKernel_reflect, sub_sub_cancel, sub_zero] at hrest
  have hi := betaKernel_integrable ha hb
  have hfirst : IntervalIntegrable (betaKernel a b) volume 0 x :=
    hi.mono_set (by
      rw [uIcc_of_le hx0, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx1)
  have hsecond : IntervalIntegrable (betaKernel a b) volume x 1 :=
    hi.mono_set (by
      rw [uIcc_of_le hx1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left hx0)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hfirst hsecond
  unfold betaCDF
  rw [htotal, hrest, ← add_div, hsum]
  exact div_self hI

theorem betaCDF_symmetric_half {a : ℝ} (ha : 0 < a) : betaCDF a a (1/2) = 1/2 := by
  have h := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := 1/2) (betaKernel a a) (1 : ℝ)
  simp only [betaKernel_reflect, sub_zero, show (1 : ℝ) - (1/2) = 1/2 by norm_num] at h
  have hright := (betaKernel_integrable_left (b := a) ha).comp_sub_left 1
  have hr : IntervalIntegrable (betaKernel a a) volume (1/2) 1 := by
    simpa only [betaKernel_reflect, sub_zero, show (1 : ℝ) - (1/2) = 1/2 by norm_num] using hright.symm
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (betaKernel_integrable_left (b := a) ha) hr
  have hn := (betaNormalizer_pos ha ha).ne'
  unfold betaCDF
  apply (div_eq_iff hn).2
  linarith

noncomputable def fixedMeanCDF (a b x k : ℝ) : ℝ := betaCDF (k * a) (k * b) x

noncomputable def binomialUpperTail (n j : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc j n, (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n-i)

theorem fixedMeanCDF_at_symmetric_midpoint {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : mean a b = 1/2) :
    fixedMeanCDF a b (1/2) k = 1/2 := by
  unfold mean at hm
  have hmul := (div_eq_iff (add_pos ha hb).ne').1 hm
  have hab : a = b := by linarith
  subst b
  exact betaCDF_symmetric_half (mul_pos hk ha)

/-- The analytic content of Theorem 1, transcribed as a proposition. It is not
asserted or used as a hypothesis for the checked supporting lemmas below. -/
def PublishedBetaClassification : Prop :=
  ∀ (a b x : ℝ), 0 < a → 0 < b → 0 < x → x < 1 →
    let m := mean a b
    let f := fixedMeanCDF a b x
    let K := Ioi (0 : ℝ)
    AnalyticOnNhd ℝ f K ∧
    (x ≤ min m (1/2) ∧ ¬(m = 1/2 ∧ x = 1/2) → StrictAntiOn f K) ∧
    (max m (1/2) ≤ x ∧ ¬(m = 1/2 ∧ x = 1/2) → StrictMonoOn f K) ∧
    (m = 1/2 → x = 1/2 → ∀ k ∈ K, f k = 1/2) ∧
    (1/2 < x → x < m → ∃ k ∈ K,
      deriv f k = 0 ∧ deriv (deriv f) k < 0 ∧
      ∀ y ∈ K, y ≠ k → f y < f k ∧ deriv f y ≠ 0) ∧
    (m < x → x < 1/2 → ∃ k ∈ K,
      deriv f k = 0 ∧ 0 < deriv (deriv f) k ∧
      ∀ y ∈ K, y ≠ k → f k < f y ∧ deriv f y ≠ 0)

/-- The full floor, reciprocal and probability quantifiers of Theorem 2,
written using the binomial beta-free probability mass sum. -/
def PublishedEqualStakesBound : Prop :=
  ∀ (t p : ℝ) (j N : ℕ), 0 < t → t ≤ 1 → 0 ≤ p → p ≤ 1 →
    0 < j → 0 < N → p ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ t →
    binomialUpperTail ⌊(j : ℝ)/t⌋₊ j p ≤ 1 - (1-p)^⌊1/t⌋₊

/-- Factorization controlling the sign of the derivative of the difference
of matched levels after imposing a fixed candidate ratio. -/
theorem branchComparisonFactor (A u r : ℝ) :
    r ^ 2 * (1 - u) * (A + u) - (1 + r * u) * (A - r * u) =
      (r + 1) * (A * (r - 1) - (A - 1) * r * u) := by
  ring

/-- For the two equal-stakes envelopes, this is the sign expression
for the derivative of the log of the ratio of the derivatives. -/
theorem derivativeRatioNumeratorNonneg
    (j n b₀ p p₀ : ℝ) (hj : 1 ≤ j) (hp : p ≤ p₀)
    (hp₀ : 0 < p₀) (henvelope : (n - b₀) * p₀ = j - 1) :
    0 ≤ (j - 1) * (1 - p) - (n - j - b₀ + 1) * p := by
  have hn : 0 ≤ n - b₀ := by
    exact nonneg_of_mul_nonneg_left (by linarith) hp₀
  have he : (j - 1) * (1 - p) - (n - j - b₀ + 1) * p =
      (n - b₀) * (p₀ - p) := by
    calc
      _ = j - 1 - (n - b₀) * p := by ring
      _ = (n - b₀) * (p₀ - p) := by rw [mul_sub, henvelope]
  rw [he]
  exact mul_nonneg hn (sub_nonneg.mpr hp)

theorem binomialUpperTailAll (j : ℕ) (p : ℝ) :
    binomialUpperTail j j p = p ^ j := by
  simp [binomialUpperTail]

theorem equalStakesThresholdOne (j : ℕ) (p : ℝ)
    (hj : 1 ≤ j) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    binomialUpperTail j j p ≤ p := by
  rw [binomialUpperTailAll]
  simpa using pow_le_pow_of_le_one hp hp₁ hj

/-- Arithmetic reduction to the reciprocal or one-fewer-trial envelope in
the equal-stakes theorem. The endpoint probability moves to 1/(b₀+1)
only in the second case. -/
theorem equalStakesEnvelope (t p : ℝ) (j N : ℕ)
    (ht : 0 < t) (hN : 0 < N) (hj : 0 < j)
    (hp : p ≤ 1/(N : ℝ)) (htN : 1/(N : ℝ) ≤ t) :
    let b₀ := ⌊(1 : ℝ)/t⌋₊
    (b₀ = N ∧ t = 1/(N : ℝ) ∧ ⌊(j : ℝ)/t⌋₊ = N*j) ∨
    (b₀ < N ∧ ⌊(j : ℝ)/t⌋₊ < (b₀+1)*j ∧ p ≤ 1/((b₀+1 : ℕ) : ℝ)) := by
  dsimp
  let q : ℝ := 1/t
  let na : ℕ := ⌊q⌋₊
  change (na = N ∧ t = 1/(N : ℝ) ∧ ⌊(j : ℝ)/t⌋₊ = N*j) ∨
    (na < N ∧ ⌊(j : ℝ)/t⌋₊ < (na+1)*j ∧ p ≤ 1/((na+1 : ℕ) : ℝ))
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hq : 0 ≤ q := by positivity
  have hqN : q ≤ (N : ℝ) := by
    change 1/t ≤ _
    apply (div_le_iff₀ ht).2
    have := (div_le_iff₀ hN').1 htN
    linarith
  have hnaN : na ≤ N := by
    exact_mod_cast (Nat.floor_le hq).trans hqN
  by_cases heq : na = N
  · left
    have hqeq : q = (N : ℝ) := by
      apply le_antisymm hqN
      simpa [← heq] using (Nat.floor_le hq)
    have heqt : t = 1/(N : ℝ) := by
      apply (eq_div_iff hN'.ne').2
      have hques : (1 : ℝ)/t = N := hqeq
      have := (div_eq_iff ht.ne').1 hques
      linarith
    refine ⟨heq, heqt, ?_⟩
    have hm : (j : ℝ)/t = ((N*j : ℕ) : ℝ) := by
      rw [Nat.cast_mul, ← hqeq]
      dsimp [q]
      ring
    rw [hm, Nat.floor_natCast]
  · right
    have hlt : na < N := lt_of_le_of_ne hnaN heq
    refine ⟨hlt, ?_, hp.trans ?_⟩
    · apply (Nat.floor_lt (by positivity)).2
      have hlim : q < (na : ℝ) + 1 := Nat.lt_floor_add_one q
      have hprod := mul_lt_mul_of_pos_right hlim hj'
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      change (j : ℝ)/t < _
      calc
        _ = q * (j : ℝ) := by dsimp [q]; ring
        _ < _ := hprod
    · apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show na+1 ≤ N by omega)

/-- Exact equality boundary of the conjecture at p=1/2 and 2m+1 trials. -/
theorem oddBinomialHalf (m : ℕ) :
    binomialUpperTail (2*m+1) (m+1) (1/2 : ℝ) = 1/2 := by
  have hI : Finset.Icc (m+1) (2*m+1) = Finset.Ico (m+1) (2*m+2) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hhalf : (∑ i ∈ Finset.Icc (m+1) (2*m+1), (2*m+1).choose i) = 4^m := by
    rw [hI]
    have hs := Finset.sum_range_add_sum_Ico
      (fun i : ℕ ↦ (2*m+1).choose i) (show m+1 ≤ 2*m+2 by omega)
    have ht : (∑ i ∈ Finset.range (2*m+2), (2*m+1).choose i) = 2^(2*m+1) := by
      simpa [Nat.add_assoc] using Nat.sum_range_choose (2*m+1)
    rw [Nat.sum_range_choose_halfway, ht] at hs
    have he : (2 : ℕ)^(2*m+1) = 2*4^m := by
      rw [pow_succ, pow_mul]
      norm_num [Nat.mul_comm]
    rw [he, two_mul (4^m : ℕ)] at hs
    exact Nat.add_left_cancel hs
  calc
    _ = ∑ i ∈ Finset.Icc (m+1) (2*m+1),
        ((2*m+1).choose i : ℝ) * (1/2 : ℝ)^(2*m+1) := by
      unfold binomialUpperTail
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : i ≤ 2*m+1 := (Finset.mem_Icc.mp hi).2
      rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, mul_assoc, ← pow_add]
      congr 2
      omega
    _ = ((4 : ℕ)^m : ℝ) * (1/2 : ℝ)^(2*m+1) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, hhalf, Nat.cast_pow]
    _ = 1/2 := by
      push_cast
      rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
      norm_num

/-- The manuscript's explicit counterexample to dropping the reciprocal
condition, stated using the same tail definition as the main theorem. -/
theorem noReciprocalCounterexample :
    binomialUpperTail 2 1 (2/5) = 16/25 ∧
    binomialUpperTail 5 2 (2/5) = 2072/3125 ∧
    binomialUpperTail 2 1 (2/5) < binomialUpperTail 5 2 (2/5) := by
  have h₂ : Finset.Icc 1 2 = {1, 2} := by decide
  have h₅ : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
  simp only [binomialUpperTail, h₂, h₅]
  norm_num [Nat.choose, Finset.sum_insert, Finset.sum_singleton]

end BetaTails
