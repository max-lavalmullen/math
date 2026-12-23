import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Jointly unknown prior and bias in persuasion

A formalization in progress of the compact lower-bound family from
"Pointwise and Worst-Case Regret in Persuasion with an Unknown Prior and Receiver Bias."

Only named, checked statements are warranted by this file. The policy-level minimax and
general pointwise regret statements require proofs in addition to the one-round constructions.
-/
namespace JointPriorBiasPersuasion

noncomputable section

def Admissible (b : ℝ) : Prop := (9 : ℝ) / 10 ≤ b ∧ b ≤ 11 / 10

def h₁ (b : ℝ) : ℝ := 1 / (2 - b)
def h₂ (b : ℝ) : ℝ := 4 / (1 + b)
def h₃ (b : ℝ) : ℝ := 4 / (2 + b)
def Z (b : ℝ) : ℝ := h₁ b + h₂ b + h₃ b

def μ₁ (b : ℝ) : ℝ := h₁ b / Z b
def μ₂ (b : ℝ) : ℝ := h₂ b / Z b
def μ₃ (b : ℝ) : ℝ := h₃ b / Z b

def receiverMean (b : ℝ) : ℝ := 2 * μ₁ b - μ₂ b - 2 * μ₃ b
def bias (b : ℝ) : ℝ := -receiverMean b / (b - receiverMean b)

def difference (b : ℝ) : ℝ := μ₃ b - (2 / 3) * μ₂ b

lemma h_bounds {b : ℝ} (hb : Admissible b) :
    ((10 : ℝ) / 11 ≤ h₁ b ∧ h₁ b ≤ 10 / 9) ∧
    ((40 : ℝ) / 21 ≤ h₂ b ∧ h₂ b ≤ 40 / 19) ∧
    ((40 : ℝ) / 31 ≤ h₃ b ∧ h₃ b ≤ 40 / 29) := by
  obtain ⟨bl, bu⟩ := hb
  have p₁ : 0 < 2 - b := by linarith
  have p₂ : 0 < 1 + b := by linarith
  have p₃ : 0 < 2 + b := by linarith
  unfold h₁ h₂ h₃
  exact ⟨⟨(le_div_iff₀ p₁).2 (by linarith), (div_le_iff₀ p₁).2 (by linarith)⟩,
    ⟨(le_div_iff₀ p₂).2 (by linarith), (div_le_iff₀ p₂).2 (by linarith)⟩,
    ⟨(le_div_iff₀ p₃).2 (by linarith), (div_le_iff₀ p₃).2 (by linarith)⟩⟩

lemma Z_bounds {b : ℝ} (hb : Admissible b) : 1 < Z b ∧ Z b < 5 := by
  obtain ⟨⟨l₁, u₁⟩, ⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := h_bounds hb
  unfold Z
  constructor <;> linarith

lemma prior_pos {b : ℝ} (hb : Admissible b) :
    ((1 : ℝ) / 6 < μ₁ b) ∧ ((1 : ℝ) / 6 < μ₂ b) ∧ ((1 : ℝ) / 6 < μ₃ b) := by
  obtain ⟨zp, zu⟩ := Z_bounds hb
  have zpos : 0 < Z b := by linarith
  obtain ⟨⟨l₁, _⟩, ⟨l₂, _⟩, ⟨l₃, _⟩⟩ := h_bounds hb
  exact ⟨(lt_div_iff₀ zpos).2 (by linarith),
    (lt_div_iff₀ zpos).2 (by linarith), (lt_div_iff₀ zpos).2 (by linarith)⟩

lemma prior_sum {b : ℝ} (hb : Admissible b) : μ₁ b + μ₂ b + μ₃ b = 1 := by
  have hz : Z b ≠ 0 := ne_of_gt (lt_trans zero_lt_one (Z_bounds hb).1)
  unfold μ₁ μ₂ μ₃
  rw [← add_div, ← add_div]
  change Z b / Z b = 1
  exact div_self hz

lemma h_contrast {b : ℝ} (hb : Admissible b) :
    (2 - b) * h₁ b = 1 ∧ (-1 - b) * h₂ b = -4 ∧ (-2 - b) * h₃ b = -4 := by
  obtain ⟨bl, bu⟩ := hb
  have p₁ : 2 - b ≠ 0 := by linarith
  have p₂ : 1 + b ≠ 0 := by linarith
  have p₃ : 2 + b ≠ 0 := by linarith
  unfold h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
    <;> ring
  · field_simp
    <;> ring

lemma prior_contrast {b : ℝ} (hb : Admissible b) :
    (2 - b) * μ₁ b = 1 / Z b ∧
    (-1 - b) * μ₂ b = -4 / Z b ∧
    (-2 - b) * μ₃ b = -4 / Z b := by
  obtain ⟨e₁, e₂, e₃⟩ := h_contrast hb
  unfold μ₁ μ₂ μ₃
  simp [← mul_div_assoc, e₁, e₂, e₃]

lemma receiverMean_formula {b : ℝ} (hb : Admissible b) :
    receiverMean b = b - 7 / Z b := by
  obtain ⟨e₁, e₂, e₃⟩ := prior_contrast hb
  have eqsum := prior_sum hb
  have scaled := congrArg (fun x : ℝ => b * x) eqsum
  unfold receiverMean
  linear_combination e₁ + e₂ + e₃ + scaled

lemma receiverMean_neg {b : ℝ} (hb : Admissible b) : receiverMean b < 0 := by
  obtain ⟨zl, zu⟩ := Z_bounds hb
  have zp : 0 < Z b := by linarith
  have hr : (7 : ℝ) / 5 < 7 / Z b := by
    apply (lt_div_iff₀ zp).2
    linarith
  rw [receiverMean_formula hb]
  linarith [hb.2]

lemma bias_bounds {b : ℝ} (hb : Admissible b) : 0 < bias b ∧ bias b < 1 := by
  have hn := receiverMean_neg hb
  have hb0 : 0 < b := by linarith [hb.1]
  have dp : 0 < b - receiverMean b := by linarith
  unfold bias
  exact ⟨div_pos (by linarith) dp, (div_lt_iff₀ dp).2 (by linarith)⟩

lemma bias_identity {b : ℝ} (hb : Admissible b) :
    (1 - bias b) * receiverMean b + bias b * b = 0 := by
  have hn := receiverMean_neg hb
  have denom : b - receiverMean b ≠ 0 := by linarith [hb.1]
  unfold bias
  field_simp
  <;> ring

def prob (b l₁ l₂ l₃ : ℝ) : ℝ := μ₁ b * l₁ + μ₂ b * l₂ + μ₃ b * l₃

def score (b l₁ l₂ l₃ : ℝ) : ℝ :=
  (1 - bias b) * receiverMean b +
    bias b * ((2 * μ₁ b * l₁ - μ₂ b * l₂ - 2 * μ₃ b * l₃) / prob b l₁ l₂ l₃)

lemma prob_pos {b l₁ l₂ l₃ : ℝ} (hb : Admissible b)
    (h₁' : 0 ≤ l₁) (h₂' : 0 ≤ l₂) (h₃' : 0 ≤ l₃)
    (hful : 0 < l₁ + l₂ + l₃) : 0 < prob b l₁ l₂ l₃ := by
  obtain ⟨p₁, p₂, p₃⟩ := prior_pos hb
  have A : (l₁ / 6) ≤ μ₁ b * l₁ := by nlinarith [mul_nonneg (sub_nonneg.2 p₁.le) h₁']
  have B : (l₂ / 6) ≤ μ₂ b * l₂ := by nlinarith [mul_nonneg (sub_nonneg.2 p₂.le) h₂']
  have C : (l₃ / 6) ≤ μ₃ b * l₃ := by nlinarith [mul_nonneg (sub_nonneg.2 p₃.le) h₃']
  unfold prob
  linarith

/-- Exact score factorization for arbitrary nonzero nonnegative signal likelihoods.
The sender's strict tie preference for action 1 is reflected by the non-strict test. -/
theorem common_response {b l₁ l₂ l₃ : ℝ} (hb : Admissible b)
    (p₁ : 0 ≤ l₁) (p₂ : 0 ≤ l₂) (p₃ : 0 ≤ l₃) (pl : 0 < l₁ + l₂ + l₃) :
    0 ≤ score b l₁ l₂ l₃ ↔ 4 * l₂ + 4 * l₃ ≤ l₁ := by
  have p := prob_pos hb p₁ p₂ p₃ pl
  have z : 0 < Z b := lt_trans zero_lt_one (Z_bounds hb).1
  have ba := bias_identity hb
  obtain ⟨c₁, c₂, c₃⟩ := prior_contrast hb
  have hnum :
      2 * μ₁ b * l₁ - μ₂ b * l₂ - 2 * μ₃ b * l₃ - b * prob b l₁ l₂ l₃ =
        (l₁ - 4 * l₂ - 4 * l₃) / Z b := by
    unfold prob
    calc
      _ = ((2 - b) * μ₁ b) * l₁ + ((-1 - b) * μ₂ b) * l₂ +
            ((-2 - b) * μ₃ b) * l₃ := by ring
      _ = _ := by rw [c₁, c₂, c₃]; ring
  have hscore :
      score b l₁ l₂ l₃ = bias b * ((l₁ - 4 * l₂ - 4 * l₃) / Z b / prob b l₁ l₂ l₃) := by
    rw [← hnum, score]
    have he : b * prob b l₁ l₂ l₃ / prob b l₁ l₂ l₃ = b := by
      field_simp
    have hs (a : ℝ) :
        (a - b * prob b l₁ l₂ l₃) / prob b l₁ l₂ l₃ = a / prob b l₁ l₂ l₃ - b := by
      rw [sub_div, he]
    rw [hs, mul_sub]
    linarith
  rw [hscore, mul_nonneg_iff_of_pos_left (bias_bounds hb).1,
    le_div_iff₀ p, zero_mul, le_div_iff₀ z, zero_mul]
  constructor <;> intro h <;> linarith

lemma difference_formula {b : ℝ} (hb : Admissible b) :
    difference b = 4 * (b - 1) / (3 * Z b * (b + 1) * (b + 2)) := by
  have p₁ : 1 + b ≠ 0 := by linarith [hb.1]
  have p₂ : 2 + b ≠ 0 := by linarith [hb.1]
  have p₃ : b + 1 ≠ 0 := by linarith [hb.1]
  have p₄ : b + 2 ≠ 0 := by linarith [hb.1]
  have z : Z b ≠ 0 := ne_of_gt (lt_trans zero_lt_one (Z_bounds hb).1)
  unfold difference μ₃ μ₂ h₃ h₂
  field_simp
  <;> ring

lemma difference_gap {b : ℝ} (hb : Admissible b) :
    |b - 1| / 25 ≤ |difference b| := by
  have zp : 0 < Z b := lt_trans zero_lt_one (Z_bounds hb).1
  have p₁ : 0 < b + 1 := by linarith [hb.1]
  have p₂ : 0 < b + 2 := by linarith [hb.1]
  have pos : 0 < 3 * Z b * (b + 1) * (b + 2) := by positivity
  have z₁ : 3 * Z b ≤ 3 * 5 := by linarith [(Z_bounds hb).2]
  have up₁ : b + 1 ≤ 21 / 10 := by linarith [hb.2]
  have up₂ : b + 2 ≤ 31 / 10 := by linarith [hb.2]
  have u₁ := mul_le_mul z₁ up₁ p₁.le (by norm_num : (0 : ℝ) ≤ 3 * 5)
  have u₂ := mul_le_mul u₁ up₂ p₂.le (by norm_num : (0 : ℝ) ≤ 3 * 5 * (21 / 10))
  have den : 3 * Z b * (b + 1) * (b + 2) ≤ 100 := by linarith
  rw [difference_formula hb, abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num),
    abs_of_pos pos]
  apply (le_div_iff₀ pos).2
  have h := mul_le_mul_of_nonneg_left den (div_nonneg (abs_nonneg (b - 1)) (by norm_num : (0 : ℝ) ≤ 25))
  linarith

structure Occupancy where
  x₁ : ℝ
  x₂ : ℝ
  x₃ : ℝ
  first_nonneg : 0 ≤ x₁
  second_nonneg : 0 ≤ x₂
  third_nonneg : 0 ≤ x₃
  first_le : x₁ ≤ 1
  receiver_constraint : 4 * x₂ + 4 * x₃ ≤ x₁

def secondScheme : Occupancy :=
  ⟨1, 1 / 4, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

def thirdScheme : Occupancy :=
  ⟨1, 0, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

def payoff (b : ℝ) (x : Occupancy) : ℝ :=
  μ₁ b / 3 * x.x₁ + ((2 / 3) * μ₂ b) * x.x₂ + μ₃ b * x.x₃

def oracle (b : ℝ) : ℝ := μ₁ b / 3 + max ((2 / 3) * μ₂ b) (μ₃ b) / 4

/-- Exact maximum over binary-action occupancies satisfying the integrated receiver constraint.
A full reduction from arbitrary history-dependent signal kernels is not stated here. -/
theorem oracle_exact {b : ℝ} (hb : Admissible b) :
    (∀ x : Occupancy, payoff b x ≤ oracle b) ∧ ∃ x : Occupancy, payoff b x = oracle b := by
  obtain ⟨p₁, p₂, p₃⟩ := prior_pos hb
  have hp₁ : 0 ≤ μ₁ b / 3 := by linarith
  have hp₂ : 0 ≤ 2 / 3 * μ₂ b := by linarith
  have hpm : 0 ≤ max (2 / 3 * μ₂ b) (μ₃ b) := hp₂.trans (le_max_left _ _)
  constructor
  · intro x
    have hx : x.x₂ + x.x₃ ≤ 1 / 4 := by linarith [x.receiver_constraint, x.first_le]
    have hb₁ := mul_le_mul_of_nonneg_left x.first_le hp₁
    have hb₂ := mul_le_mul_of_nonneg_right (le_max_left (2 / 3 * μ₂ b) (μ₃ b)) x.second_nonneg
    have hb₃ := mul_le_mul_of_nonneg_right (le_max_right (2 / 3 * μ₂ b) (μ₃ b)) x.third_nonneg
    have hb₄ := mul_le_mul_of_nonneg_left hx hpm
    unfold payoff oracle
    rw [mul_add] at hb₄
    linarith
  · rcases le_total (2 / 3 * μ₂ b) (μ₃ b) with le | le
    · refine ⟨thirdScheme, ?_⟩
      unfold payoff oracle thirdScheme
      rw [max_eq_right le]
      ring
    · refine ⟨secondScheme, ?_⟩
      unfold payoff oracle secondScheme
      rw [max_eq_left le]
      ring

lemma positive_regret {b : ℝ} (hb : Admissible b) (hd : 0 ≤ difference b) (x : Occupancy) :
    difference b * (1 / 4 - x.x₃) ≤ oracle b - payoff b x := by
  obtain ⟨p₁, p₂, _⟩ := prior_pos hb
  unfold difference at hd
  have m : 2 / 3 * μ₂ b ≤ μ₃ b := sub_nonneg.mp hd
  have h₁ : 0 ≤ μ₁ b / 3 := by linarith
  have h₂ : 0 ≤ 2 / 3 * μ₂ b := by linarith
  have y : x.x₂ ≤ 1 / 4 - x.x₃ := by linarith [x.receiver_constraint, x.first_le]
  have A := mul_le_mul_of_nonneg_left x.first_le h₁
  have B := mul_le_mul_of_nonneg_left y h₂
  unfold oracle payoff difference
  rw [max_eq_right m]
  nlinarith

lemma negative_regret {b : ℝ} (hb : Admissible b) (hd : difference b ≤ 0) (x : Occupancy) :
    -difference b * x.x₃ ≤ oracle b - payoff b x := by
  obtain ⟨p₁, p₂, _⟩ := prior_pos hb
  unfold difference at hd
  have m : μ₃ b ≤ 2 / 3 * μ₂ b := sub_nonpos.mp hd
  have h₁ : 0 ≤ μ₁ b / 3 := by linarith
  have h₂ : 0 ≤ 2 / 3 * μ₂ b := by linarith
  have y : x.x₂ ≤ 1 / 4 - x.x₃ := by linarith [x.receiver_constraint, x.first_le]
  have A := mul_le_mul_of_nonneg_left x.first_le h₁
  have B := mul_le_mul_of_nonneg_left y h₂
  unfold oracle payoff difference
  rw [max_eq_left m]
  nlinarith



structure FiniteSignal (S : Type*) [Fintype S] where
  l₁ : S → ℝ
  l₂ : S → ℝ
  l₃ : S → ℝ
  nonneg₁ : ∀ s, 0 ≤ l₁ s
  nonneg₂ : ∀ s, 0 ≤ l₂ s
  nonneg₃ : ∀ s, 0 ≤ l₃ s
  sum₁ : ∑ s, l₁ s = 1
  sum₂ : ∑ s, l₂ s = 1
  sum₃ : ∑ s, l₃ s = 1

/-- The action-1 likelihood region for the common-response family. -/
def winner {S : Type*} [Fintype S] (K : FiniteSignal S) (s : S) : Prop :=
  4 * K.l₂ s + 4 * K.l₃ s ≤ K.l₁ s

lemma winner_is_actual_best {S : Type*} [Fintype S] {b : ℝ}
    (hb : Admissible b) (K : FiniteSignal S) {s : S}
    (h : 0 < K.l₁ s + K.l₂ s + K.l₃ s) :
    winner K s ↔ 0 ≤ score b (K.l₁ s) (K.l₂ s) (K.l₃ s) :=
  (common_response hb (K.nonneg₁ s) (K.nonneg₂ s) (K.nonneg₃ s) h).symm

/-- Aggregate the likelihood of all signals inducing action 1. -/
def aggregate {S : Type*} [Fintype S] (K : FiniteSignal S) : Occupancy := by
  classical
  let W : Finset S := Finset.univ.filter (winner K)
  refine ⟨∑ s ∈ W, K.l₁ s, ∑ s ∈ W, K.l₂ s, ∑ s ∈ W, K.l₃ s,
    Finset.sum_nonneg (fun _ _ => K.nonneg₁ _),
    Finset.sum_nonneg (fun _ _ => K.nonneg₂ _),
    Finset.sum_nonneg (fun _ _ => K.nonneg₃ _), ?_, ?_⟩
  · rw [← K.sum₁]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) (fun s _ _ => K.nonneg₁ s)
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    exact (Finset.mem_filter.mp hs).2

def twoSignal (x : Occupancy) : FiniteSignal Bool := by
  refine ⟨fun s => if s then x.x₁ else 1 - x.x₁,
    fun s => if s then x.x₂ else 1 - x.x₂,
    fun s => if s then x.x₃ else 1 - x.x₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    cases s <;> simp <;> linarith [x.first_nonneg, x.first_le]
  · intro s
    cases s <;> simp <;> linarith [x.second_nonneg, x.third_nonneg, x.receiver_constraint, x.first_le]
  · intro s
    cases s <;> simp <;> linarith [x.second_nonneg, x.third_nonneg, x.receiver_constraint, x.first_le]
  all_goals simp

lemma twoSignal_winner (x : Occupancy) (s : Bool) : winner (twoSignal x) s ↔ s = true := by
  cases s
  · simp [winner, twoSignal]
    linarith [x.receiver_constraint]
  · simpa [winner, twoSignal] using x.receiver_constraint

lemma binary_implementation (x : Occupancy) : aggregate (twoSignal x) = x := by
  classical
  have H : Finset.univ.filter (winner (twoSignal x)) = ({true} : Finset Bool) := by
    ext s
    simp [twoSignal_winner]
  cases x
  simp only [aggregate, H, Finset.sum_singleton]
  rfl

theorem finite_signal_optimum {b : ℝ} (hb : Admissible b) :
    (∀ {S : Type*} [Fintype S] (K : FiniteSignal S), payoff b (aggregate K) ≤ oracle b) ∧
    ∃ K : FiniteSignal Bool, payoff b (aggregate K) = oracle b := by
  obtain ⟨bound, x, opt⟩ := oracle_exact hb
  exact ⟨fun K => bound (aggregate K), ⟨twoSignal x, by simpa [binary_implementation] using opt⟩⟩


section MeasurableSignals

open MeasureTheory

variable {S : Type*} [MeasurableSpace S]

/-- Three probability laws of an arbitrary measurable signal, one per state. -/
structure SignalLaws (S : Type*) [MeasurableSpace S] where
  P₁ : Measure S
  P₂ : Measure S
  P₃ : Measure S
  prob₁ : IsProbabilityMeasure P₁
  prob₂ : IsProbabilityMeasure P₂
  prob₃ : IsProbabilityMeasure P₃

def SignalLaws.reference (K : SignalLaws S) : Measure S := K.P₁ + K.P₂ + K.P₃

def SignalLaws.l₁ (K : SignalLaws S) (s : S) : ℝ := (K.P₁.rnDeriv K.reference s).toReal
def SignalLaws.l₂ (K : SignalLaws S) (s : S) : ℝ := (K.P₂.rnDeriv K.reference s).toReal
def SignalLaws.l₃ (K : SignalLaws S) (s : S) : ℝ := (K.P₃.rnDeriv K.reference s).toReal

def SignalLaws.accept (K : SignalLaws S) : Set S := {s | 4 * K.l₂ s + 4 * K.l₃ s ≤ K.l₁ s}

lemma SignalLaws.measurable_accept (K : SignalLaws S) : MeasurableSet K.accept := by
  have l₁ : Measurable K.l₁ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have l₂ : Measurable K.l₂ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have l₃ : Measurable K.l₃ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  exact measurableSet_le ((measurable_const.mul l₂).add (measurable_const.mul l₃)) l₁

lemma SignalLaws.density_accept (K : SignalLaws S) {b : ℝ} (hb : Admissible b) {s : S}
    (h : 0 < K.l₁ s + K.l₂ s + K.l₃ s) :
    s ∈ K.accept ↔ 0 ≤ score b (K.l₁ s) (K.l₂ s) (K.l₃ s) :=
  (common_response hb ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg h).symm

/-- The integrated likelihood of action 1 satisfies the same feasible-region constraint
for arbitrary measurable conditional signal laws, not only finite signal alphabets. -/
def aggregateLaws (K : SignalLaws S) : Occupancy := by
  letI := K.prob₁
  letI := K.prob₂
  letI := K.prob₃
  letI : IsFiniteMeasure K.reference := by unfold SignalLaws.reference; infer_instance
  have hi₁ : Integrable K.l₁ K.reference := Measure.integrable_toReal_rnDeriv
  have hi₂ : Integrable K.l₂ K.reference := Measure.integrable_toReal_rnDeriv
  have hi₃ : Integrable K.l₃ K.reference := Measure.integrable_toReal_rnDeriv
  refine ⟨∫ x in K.accept, K.l₁ x ∂K.reference,
    ∫ x in K.accept, K.l₂ x ∂K.reference,
    ∫ x in K.accept, K.l₃ x ∂K.reference,
    integral_nonneg (fun _ => ENNReal.toReal_nonneg),
    integral_nonneg (fun _ => ENNReal.toReal_nonneg),
    integral_nonneg (fun _ => ENNReal.toReal_nonneg), ?_, ?_⟩
  · have hle : K.P₁ ≤ K.reference := by
      unfold SignalLaws.reference
      exact (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
    calc
      _ ≤ ∫ x, K.l₁ x ∂K.reference :=
        integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hi₁
      _ = 1 := by
        unfold SignalLaws.l₁
        rw [Measure.integral_toReal_rnDeriv hle.absolutelyContinuous]
        simp [measureReal_def]
  · have h₂ := (hi₂.restrict (s := K.accept)).const_mul (4 : ℝ)
    have h₃ := (hi₃.restrict (s := K.accept)).const_mul (4 : ℝ)
    have hle :
        (∫ x in K.accept, 4 * K.l₂ x + 4 * K.l₃ x ∂K.reference) ≤
        ∫ x in K.accept, K.l₁ x ∂K.reference :=
      integral_mono_ae (h₂.add h₃) hi₁.restrict
        ((ae_restrict_mem K.measurable_accept).mono fun _ hx => hx)
    rwa [integral_add h₂ h₃, integral_const_mul, integral_const_mul] at hle

theorem measurable_signal_upper {b : ℝ} (hb : Admissible b) (K : SignalLaws S) :
    payoff b (aggregateLaws K) ≤ oracle b := (oracle_exact hb).1 _

end MeasurableSignals

private lemma reciprocal_lipschitz {c x y K : ℝ}
    (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) (hK : c ≤ K * (x * y)) :
    |c / x - c / y| ≤ K * |y - x| := by
  have he : c / x - c / y = c * (y - x) / (x * y) := by
    field_simp
    <;> ring
  rw [he, abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos (mul_pos hx hy)]
  apply (div_le_iff₀ (mul_pos hx hy)).2
  calc
    c * |y - x| ≤ (K * (x * y)) * |y - x| :=
      mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    _ = K * |y - x| * (x * y) := by ring

lemma h_lipschitz {b b' : ℝ} (hb : Admissible b) (hb' : Admissible b') :
    |h₁ b - h₁ b'| ≤ 2 * |b - b'| ∧
    |h₂ b - h₂ b'| ≤ 2 * |b - b'| ∧
    |h₃ b - h₃ b'| ≤ |b - b'| := by
  have x₁ : 9 / 10 ≤ 2 - b := by linarith [hb.2]
  have y₁ : 9 / 10 ≤ 2 - b' := by linarith [hb'.2]
  have x₂ : 19 / 10 ≤ 1 + b := by linarith [hb.1]
  have y₂ : 19 / 10 ≤ 1 + b' := by linarith [hb'.1]
  have x₃ : 29 / 10 ≤ 2 + b := by linarith [hb.1]
  have y₃ : 29 / 10 ≤ 2 + b' := by linarith [hb'.1]
  have xp₁ : 0 < 2 - b := by linarith
  have yp₁ : 0 < 2 - b' := by linarith
  have xp₂ : 0 < 1 + b := by linarith
  have yp₂ : 0 < 1 + b' := by linarith
  have xp₃ : 0 < 2 + b := by linarith
  have yp₃ : 0 < 2 + b' := by linarith
  have B₁ := mul_le_mul x₁ y₁ (by norm_num : (0 : ℝ) ≤ 9 / 10) xp₁.le
  have B₂ := mul_le_mul x₂ y₂ (by norm_num : (0 : ℝ) ≤ 19 / 10) xp₂.le
  have B₃ := mul_le_mul x₃ y₃ (by norm_num : (0 : ℝ) ≤ 29 / 10) xp₃.le
  have H₁ : (1 : ℝ) ≤ 2 * ((2 - b) * (2 - b')) := by linarith
  have H₂ : (4 : ℝ) ≤ 2 * ((1 + b) * (1 + b')) := by linarith
  have H₃ : (4 : ℝ) ≤ 1 * ((2 + b) * (2 + b')) := by linarith
  have E₁ : (2 - b') - (2 - b) = b - b' := by ring
  have E₂ : (1 + b') - (1 + b) = -(b - b') := by ring
  have E₃ : (2 + b') - (2 + b) = -(b - b') := by ring
  unfold h₁ h₂ h₃
  have o₁ := reciprocal_lipschitz (by norm_num : (0 : ℝ) ≤ 1) xp₁ yp₁ H₁
  have o₂ := reciprocal_lipschitz (by norm_num : (0 : ℝ) ≤ 4) xp₂ yp₂ H₂
  have o₃ := reciprocal_lipschitz (by norm_num : (0 : ℝ) ≤ 4) xp₃ yp₃ H₃
  rw [E₁] at o₁
  rw [E₂, abs_neg] at o₂
  rw [E₃, abs_neg, one_mul] at o₃
  exact ⟨o₁, o₂, o₃⟩

lemma Z_lipschitz {b b' : ℝ} (hb : Admissible b) (hb' : Admissible b') :
    |Z b - Z b'| ≤ 5 * |b - b'| := by
  obtain ⟨c₁, c₂, c₃⟩ := h_lipschitz hb hb'
  have he : Z b - Z b' = (h₁ b - h₁ b') + (h₂ b - h₂ b') + (h₃ b - h₃ b') := by
    unfold Z
    ring
  rw [he]
  linarith [abs_add_le (h₁ b - h₁ b' + (h₂ b - h₂ b')) (h₃ b - h₃ b'),
    abs_add_le (h₁ b - h₁ b') (h₂ b - h₂ b')]

private lemma normalize_lipschitz {h h' z z' d : ℝ}
    (dh : |h - h'| ≤ 2 * d) (dz : |z - z'| ≤ 5 * d)
    (hz : 1 ≤ z) (hz' : 0 < z') (hh' : 0 ≤ h') (hh2 : h' ≤ z') :
    |h / z - h' / z'| ≤ 7 * d := by
  have zp : 0 < z := by linarith
  have frac : 0 ≤ h' / z' ∧ h' / z' ≤ 1 :=
    ⟨div_nonneg hh' hz'.le, (div_le_iff₀ hz').2 (by simpa using hh2)⟩
  have he : h / z - h' / z' = ((h - h') - (h' / z') * (z - z')) / z := by
    field_simp
    <;> ring
  rw [he, abs_div, abs_of_pos zp]
  apply (div_le_iff₀ zp).2
  have p := abs_sub_le (h - h') 0 ((h' / z') * (z - z'))
  norm_num [abs_mul, abs_of_nonneg frac.1] at p
  have sm : (h' / z') * |z - z'| ≤ 1 * |z - z'| :=
    mul_le_mul_of_nonneg_right frac.2 (abs_nonneg _)
  have dn : 0 ≤ d := by linarith [abs_nonneg (h - h')]
  have f : 7 * d ≤ 7 * d * z := by
    simpa using mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 7 * d)
  linarith

lemma prior_lipschitz {b b' : ℝ} (hb : Admissible b) (hb' : Admissible b') :
    |μ₁ b - μ₁ b'| ≤ 7 * |b - b'| ∧
    |μ₂ b - μ₂ b'| ≤ 7 * |b - b'| ∧
    |μ₃ b - μ₃ b'| ≤ 7 * |b - b'| := by
  obtain ⟨c₁, c₂, c₃⟩ := h_lipschitz hb hb'
  obtain ⟨⟨l₁, _⟩, ⟨l₂, _⟩, ⟨l₃, _⟩⟩ := h_bounds hb'
  have z₁ := (Z_bounds hb).1.le
  have z₂ : 0 < Z b' := lt_trans zero_lt_one (Z_bounds hb').1
  have cz := Z_lipschitz hb hb'
  have c₃' : |h₃ b - h₃ b'| ≤ 2 * |b - b'| := by linarith [abs_nonneg (b - b')]
  unfold μ₁ μ₂ μ₃
  refine ⟨normalize_lipschitz c₁ cz z₁ z₂ (by linarith) ?_,
    normalize_lipschitz c₂ cz z₁ z₂ (by linarith) ?_,
    normalize_lipschitz c₃' cz z₁ z₂ (by linarith) ?_⟩ <;> unfold Z <;> linarith


def prior (b : ℝ) : Fin 3 → ℝ := ![μ₁ b, μ₂ b, μ₃ b]

lemma prior_coordinate_pos {b : ℝ} (hb : Admissible b) (i : Fin 3) :
    1 / 6 < prior b i := by
  obtain ⟨a, d, c⟩ := prior_pos hb
  fin_cases i
  · simpa [prior] using a
  · simpa [prior] using d
  · simpa [prior] using c

lemma prior_mass_one {b : ℝ} (hb : Admissible b) : ∑ i : Fin 3, prior b i = 1 := by
  simpa [Fin.sum_univ_three, prior] using prior_sum hb

lemma prior_coordinate_lipschitz {b b' : ℝ} (hb : Admissible b) (hb' : Admissible b')
    (i : Fin 3) : |prior b i - prior b' i| ≤ 7 * |b - b'| := by
  obtain ⟨a, d, c⟩ := prior_lipschitz hb hb'
  fin_cases i
  · simpa [prior] using a
  · simpa [prior] using d
  · simpa [prior] using c

def History : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin 3 × History n

instance historyFintype : (n : ℕ) → Fintype (History n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI : Fintype (History n) := historyFintype n
    inferInstanceAs (Fintype (Fin 3 × History n))

def productMass (p : Fin 3 → ℝ) : (n : ℕ) → History n → ℝ
  | 0, _ => 1
  | n + 1, ω => p ω.1 * productMass p n ω.2

lemma productMass_pos {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (n : ℕ) (ω : History n) :
    0 < productMass p n ω := by
  induction n with
  | zero => simp [productMass]
  | succ n ih => exact mul_pos (hp ω.1) (ih ω.2)

lemma productMass_sum (p : Fin 3 → ℝ) (n : ℕ) :
    ∑ ω : History n, productMass p n ω = (∑ i : Fin 3, p i) ^ n := by
  induction n with
  | zero => simp [History, productMass, historyFintype]
  | succ n ih =>
    change (∑ ω : Fin 3 × History n, p ω.1 * productMass p n ω.2) = _
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ, mul_comm]

lemma productMass_ratio_sum (p q : Fin 3 → ℝ) (n : ℕ) :
    ∑ ω : History n, productMass p n ω ^ 2 / productMass q n ω =
      (∑ i : Fin 3, p i ^ 2 / q i) ^ n := by
  have hyp (ω : History n) :
      productMass p n ω ^ 2 / productMass q n ω =
        productMass (fun i => p i ^ 2 / q i) n ω := by
    induction n with
    | zero => simp [productMass]
    | succ n ind =>
      change (p ω.1 * productMass p n ω.2) ^ 2 / (q ω.1 * productMass q n ω.2) =
        (p ω.1 ^ 2 / q ω.1) * productMass (fun i => p i ^ 2 / q i) n ω.2
      rw [← ind ω.2, mul_pow, mul_div_mul_comm]
  simp_rw [hyp, productMass_sum]

lemma prior_ratio_sum {b b' δ : ℝ} (hb : Admissible b) (hb' : Admissible b')
    (hd : |b - b'| ≤ 2 * δ) :
    (∑ i : Fin 3, prior b i ^ 2 / prior b' i) ≤ 1 + 3528 * δ ^ 2 := by
  have δp : 0 ≤ δ := by linarith [abs_nonneg (b - b'), hd]
  have ppos (i : Fin 3) : 0 < prior b' i := by linarith [prior_coordinate_pos hb' i]
  have h (i : Fin 3) :
      (prior b i - prior b' i) ^ 2 / prior b' i ≤ 1176 * δ ^ 2 := by
    have d := prior_coordinate_lipschitz hb hb' i
    have hye : |prior b i - prior b' i| ≤ 14 * δ := by linarith
    have hsq : (prior b i - prior b' i) ^ 2 ≤ (14 * δ) ^ 2 := by
      rw [← sq_abs (prior b i - prior b' i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hye 2
    apply (div_le_iff₀ (ppos i)).2
    have he : (1 : ℝ) / 6 ≤ prior b' i := (prior_coordinate_pos hb' i).le
    have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1176 : ℝ) * δ ^ 2)
    nlinarith
  have algebra (i : Fin 3) :
      prior b i ^ 2 / prior b' i =
        (prior b i - prior b' i) ^ 2 / prior b' i + 2 * prior b i - prior b' i := by
    field_simp [ne_of_gt (ppos i)]
    <;> ring
  simp_rw [algebra, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [prior_mass_one hb, prior_mass_one hb']
  have H : (∑ i : Fin 3, (prior b i - prior b' i) ^ 2 / prior b' i) ≤
      ∑ _ : Fin 3, 1176 * δ ^ 2 := by
    exact Finset.sum_le_sum (fun i _ => h i)
  norm_num at H
  linarith

lemma bounded_power {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hn : (n : ℝ) * s < 1) :
    (1 + s) ^ n * (1 - (n : ℝ) * s) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast at hn ⊢
    have h₁ : (n : ℝ) * s ≤ ((n : ℝ) + 1) * s := by linarith
    have h₂ := ih (lt_of_le_of_lt h₁ hn)
    have he : (1 + s) * (1 - ((n : ℝ) + 1) * s) ≤ 1 - (n : ℝ) * s := by
      have hnm : 0 ≤ ((n : ℝ) + 1) * (s * s) := by positivity
      nlinarith
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans h₂

/-- Finite two-experiment test bound. This avoids a dependency on KL and Pinsker's inequality. -/
lemma test_separation {Ω : Type*} [Fintype Ω] {p q f : Ω → ℝ}
    (hp : ∑ ω, p ω = 1) (hq : ∑ ω, q ω = 1) (hqpos : ∀ ω, 0 < q ω)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hqratio : ∑ ω, p ω ^ 2 / q ω ≤ 2) :
    1 / 2 ≤ ∑ ω, p ω * (1 - f ω) + ∑ ω, q ω * f ω := by
  have hsum (ω : Ω) :
      (p ω - q ω) * (f ω - 1 / 2) ≤ ((p ω - q ω) ^ 2 / q ω + q ω) / 4 := by
    have qh := hqpos ω
    have h₁ : 0 ≤ q ω := qh.le
    have hh : |f ω - 1 / 2| ≤ 1 / 2 := abs_le.mpr (by constructor <;> linarith [(hf ω).1, (hf ω).2])
    have hc := mul_le_mul_of_nonneg_left hh (abs_nonneg (p ω - q ω))
    have H := le_abs_self ((p ω - q ω) * (f ω - 1 / 2))
    rw [abs_mul] at H
    have d := sq_nonneg (|p ω - q ω| - q ω)
    have sq : |p ω - q ω| ^ 2 = (p ω - q ω) ^ 2 := sq_abs _
    rw [show ((p ω - q ω) ^ 2 / q ω + q ω) / 4 =
        ((p ω - q ω) ^ 2 + q ω ^ 2) / (4 * q ω) by field_simp [ne_of_gt qh] <;> ring]
    have hi : |p ω - q ω| * (1 / 2) ≤ ((p ω - q ω) ^ 2 + q ω ^ 2) / (4 * q ω) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * q ω)).2
      nlinarith [d, sq]
    exact H.trans (hc.trans hi)
  have hχ (ω : Ω) : (p ω - q ω) ^ 2 / q ω + q ω =
      p ω ^ 2 / q ω - 2 * p ω + 2 * q ω := by
    field_simp [ne_of_gt (hqpos ω)]
    <;> ring
  have hsum' : (∑ ω, (p ω - q ω) * (f ω - 1 / 2)) ≤
      ∑ ω, (p ω ^ 2 / q ω - 2 * p ω + 2 * q ω) / 4 := by
    exact Finset.sum_le_sum (fun ω _ => by rw [← hχ]; exact hsum ω)
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum'
  rw [hp, hq] at hsum'
  have he₁ : ∑ ω, (p ω - q ω) * (f ω - 1 / 2) =
      (∑ ω, p ω * f ω) - (∑ ω, q ω * f ω) := by
    have eq (ω : Ω) : (p ω - q ω) * (f ω - 1 / 2) =
        p ω * f ω - q ω * f ω - p ω / 2 + q ω / 2 := by ring
    simp_rw [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hp, hq]
    ring
  have he₂ : ∑ ω, p ω * (1 - f ω) = 1 - (∑ ω, p ω * f ω) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hp]
  rw [he₁] at hsum'
  rw [he₂]
  linarith


def ChoiceRule := (k : ℕ) → History k → Occupancy

def roundRegret (b : ℝ) (k : ℕ) (f : ChoiceRule) : ℝ :=
  ∑ ω : History k, productMass (prior b) k ω * (oracle b - payoff b (f k ω))

def totalRegret (b : ℝ) (T : ℕ) (f : ChoiceRule) : ℝ :=
  ∑ k ∈ Finset.range T, roundRegret b k f

set_option maxHeartbeats 800000 in
/-- Compact-family lower bound in the finite histories model. The choice can be an expected
occupancy conditional on the preceding state history; the occupancy constraints are convex.
The statement does not itself establish the reduction from arbitrary measurable signal policies. -/
theorem compact_family_lower_bound (T : ℕ) (hT : 0 < T) (f : ChoiceRule) :
    ∃ b, Admissible b ∧ Real.sqrt (T : ℝ) / 40000 ≤ totalRegret b T f := by
  let δ : ℝ := 1 / (100 * Real.sqrt (T : ℝ))
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have ht1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have rt : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 ht
  have rs : (Real.sqrt (T : ℝ)) ^ 2 = T := Real.sq_sqrt ht.le
  have hr1 : 1 ≤ Real.sqrt (T : ℝ) := by
    simpa using Real.sqrt_le_sqrt ht1
  have δpos : 0 < δ := by unfold δ; positivity
  have δu : δ ≤ 1 / 100 := by
    unfold δ
    exact (div_le_iff₀ (by positivity : 0 < 100 * Real.sqrt (T : ℝ))).2 (by linarith)
  let bPlus : ℝ := 1 + δ
  let bMinus : ℝ := 1 - δ
  have hp : Admissible bPlus := by
    unfold Admissible bPlus
    exact ⟨by linarith, by linarith⟩
  have hm : Admissible bMinus := by
    unfold Admissible bMinus
    exact ⟨by linarith, by linarith⟩
  have rhoPlus : 0 ≤ difference bPlus := by
    rw [difference_formula hp]
    have e : bPlus - 1 = δ := by unfold bPlus; ring
    rw [e]
    have z : 0 < Z bPlus := lt_trans zero_lt_one (Z_bounds hp).1
    have p : 0 < bPlus + 1 := by linarith [hp.1]
    have q : 0 < bPlus + 2 := by linarith [hp.1]
    positivity
  have rhoMinus : difference bMinus ≤ 0 := by
    rw [difference_formula hm]
    have e : bMinus - 1 = -δ := by unfold bMinus; ring
    rw [e]
    have z : 0 < Z bMinus := lt_trans zero_lt_one (Z_bounds hm).1
    have p : 0 < bMinus + 1 := by linarith [hm.1]
    have q : 0 < bMinus + 2 := by linarith [hm.1]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have GPlus : δ / 25 ≤ difference bPlus := by
    have e : bPlus - 1 = δ := by unfold bPlus; ring
    simpa [e, abs_of_nonneg δpos.le, abs_of_nonneg rhoPlus] using difference_gap hp
  have GMinus : δ / 25 ≤ -difference bMinus := by
    have e : bMinus - 1 = -δ := by unfold bMinus; ring
    simpa [e, abs_of_nonneg δpos.le, abs_of_nonpos rhoMinus] using difference_gap hm
  have Eχ : (∑ i : Fin 3, prior bPlus i ^ 2 / prior bMinus i) ≤ 1 + 3528 * δ ^ 2 := by
    apply prior_ratio_sum hp hm
    have e : bPlus - bMinus = 2 * δ := by unfold bPlus bMinus; ring
    rw [e, abs_of_nonneg (by positivity : 0 ≤ 2 * δ)]
  have dt : (T : ℝ) * δ ^ 2 = 1 / 10000 := by
    unfold δ
    rw [div_pow, mul_pow, rs]
    field_simp [ne_of_gt ht]
    <;> ring
  have hh (k : ℕ) (hk : k ≤ T) :
      ∑ ω : History k, productMass (prior bPlus) k ω ^ 2 / productMass (prior bMinus) k ω ≤ 2 := by
    have hk' : (k : ℝ) ≤ T := by exact_mod_cast hk
    have B := mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (3528 : ℝ) * δ ^ 2)
    have C : (k : ℝ) * (3528 * δ ^ 2) ≤ 1 / 2 := by nlinarith [B, dt]
    have C' : (k : ℝ) * (3528 * δ ^ 2) < 1 := by linarith
    have L := bounded_power (by positivity : 0 ≤ (3528 : ℝ) * δ ^ 2) k C'
    have cnon : 0 ≤ (∑ i : Fin 3, prior bPlus i ^ 2 / prior bMinus i) := by
      exact Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (by linarith [prior_coordinate_pos hm i]))
    have χpow := pow_le_pow_left₀ cnon Eχ k
    have L' : (1 + 3528 * δ ^ 2) ^ k ≤ 2 := by
      have A : 1 / 2 ≤ 1 - (k : ℝ) * (3528 * δ ^ 2) := by linarith
      have B := mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ (1 + 3528 * δ ^ 2) ^ k)
      linarith
    rw [productMass_ratio_sum]
    exact χpow.trans L'
  have steps (k : ℕ) (hk : k < T) :
      δ / 200 ≤ roundRegret bPlus k f + roundRegret bMinus k f := by
    let test : History k → ℝ := fun ω => 4 * (f k ω).x₃
    have hf (ω : History k) : 0 ≤ test ω ∧ test ω ≤ 1 := by
      unfold test
      exact ⟨by linarith [(f k ω).third_nonneg],
             by linarith [(f k ω).receiver_constraint, (f k ω).second_nonneg, (f k ω).first_le]⟩
    have ppos (ω : History k) : 0 < productMass (prior bPlus) k ω :=
      productMass_pos (fun i => by linarith [prior_coordinate_pos hp i]) k ω
    have qpos (ω : History k) : 0 < productMass (prior bMinus) k ω :=
      productMass_pos (fun i => by linarith [prior_coordinate_pos hm i]) k ω
    have ps : ∑ ω : History k, productMass (prior bPlus) k ω = 1 := by
      rw [productMass_sum, prior_mass_one hp, one_pow]
    have qs : ∑ ω : History k, productMass (prior bMinus) k ω = 1 := by
      rw [productMass_sum, prior_mass_one hm, one_pow]
    have SB := test_separation ps qs qpos hf (hh k hk.le)
    have L (ω : History k) : (δ / 100) * (1 - test ω) ≤ oracle bPlus - payoff bPlus (f k ω) := by
      have hh' : 0 ≤ 1 / 4 - (f k ω).x₃ := by linarith [(hf ω).2]
      have A := mul_le_mul_of_nonneg_right GPlus hh'
      have B := positive_regret hp rhoPlus (f k ω)
      dsimp [test]
      nlinarith
    have R (ω : History k) : (δ / 100) * test ω ≤ oracle bMinus - payoff bMinus (f k ω) := by
      have A := mul_le_mul_of_nonneg_right GMinus (f k ω).third_nonneg
      have B := negative_regret hm rhoMinus (f k ω)
      dsimp [test]
      nlinarith
    have SumL : (∑ ω : History k, productMass (prior bPlus) k ω * ((δ / 100) * (1 - test ω))) ≤
        roundRegret bPlus k f :=
      Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (L ω) (ppos ω).le)
    have SumR : (∑ ω : History k, productMass (prior bMinus) k ω * ((δ / 100) * test ω)) ≤
        roundRegret bMinus k f :=
      Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (R ω) (qpos ω).le)
    have move (a x : ℝ) : a * (δ / 100 * x) = δ / 100 * (a * x) := by ring
    simp_rw [move, ← Finset.mul_sum] at SumL SumR
    have W := mul_le_mul_of_nonneg_left SB (by positivity : 0 ≤ δ / 100)
    nlinarith
  have tot : (T : ℝ) * (δ / 200) ≤ totalRegret bPlus T f + totalRegret bMinus T f := by
    have H : (∑ _ ∈ Finset.range T, δ / 200) ≤
        ∑ k ∈ Finset.range T, (roundRegret bPlus k f + roundRegret bMinus k f) :=
      Finset.sum_le_sum (fun k hk => steps k (Finset.mem_range.mp hk))
    simpa [totalRegret, Finset.sum_add_distrib] using H
  have eq : (T : ℝ) * (δ / 200) = 2 * (Real.sqrt (T : ℝ) / 40000) := by
    unfold δ
    field_simp [ne_of_gt rt]
    nlinarith [rs]
  rw [eq] at tot
  by_cases p : Real.sqrt (T : ℝ) / 40000 ≤ totalRegret bPlus T f
  · exact ⟨bPlus, hp, p⟩
  · exact ⟨bMinus, hm, by linarith⟩


def observed (i : Fin 3) : ℝ := ![0, -2 / 3, 1] i

def sampleSum : (n : ℕ) → History n → ℝ
  | 0, _ => 0
  | n + 1, ω => observed ω.1 + sampleSum n ω.2

def centeredSum (b : ℝ) : (n : ℕ) → History n → ℝ
  | 0, _ => 0
  | n + 1, ω => observed ω.1 - difference b + centeredSum b n ω.2

lemma centeredSum_formula (b : ℝ) (n : ℕ) (ω : History n) :
    centeredSum b n ω = sampleSum n ω - (n : ℝ) * difference b := by
  induction n with
  | zero => simp [centeredSum, sampleSum]
  | succ n ih =>
    simp only [centeredSum, sampleSum, ih ω.2, Nat.cast_succ]
    ring

lemma observed_mean (b : ℝ) : ∑ i : Fin 3, prior b i * observed i = difference b := by
  simp [Fin.sum_univ_three, observed, prior, difference]
  ring

lemma centered_observed_mean {b : ℝ} (hb : Admissible b) :
    ∑ i : Fin 3, prior b i * (observed i - difference b) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, prior_mass_one hb, observed_mean]
  ring

lemma centered_observed_second {b : ℝ} (hb : Admissible b) :
    (∑ i : Fin 3, prior b i * (observed i - difference b) ^ 2) ≤ 1 := by
  have hpos (i : Fin 3) : 0 ≤ prior b i := by linarith [prior_coordinate_pos hb i]
  have obsBound (i : Fin 3) : observed i ^ 2 ≤ 1 := by
    fin_cases i <;> norm_num [observed]
  have second : (∑ i : Fin 3, prior b i * observed i ^ 2) ≤ 1 := by
    have H : (∑ i : Fin 3, prior b i * observed i ^ 2) ≤ ∑ i : Fin 3, prior b i :=
      Finset.sum_le_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_left (obsBound i) (hpos i))
    rwa [prior_mass_one hb] at H
  have alg (i : Fin 3) : prior b i * (observed i - difference b) ^ 2 =
      prior b i * observed i ^ 2 -
        2 * difference b * (prior b i * observed i) + prior b i * difference b ^ 2 := by ring
  simp_rw [alg, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, observed_mean, prior_mass_one hb]
  nlinarith [sq_nonneg (difference b)]

lemma centered_first {b : ℝ} (hb : Admissible b) (n : ℕ) :
    ∑ ω : History n, productMass (prior b) n ω * centeredSum b n ω = 0 := by
  induction n with
  | zero => simp [History, historyFintype, centeredSum, productMass]
  | succ n ih =>
    change (∑ ω : Fin 3 × History n, (prior b ω.1 * productMass (prior b) n ω.2) *
      (observed ω.1 - difference b + centeredSum b n ω.2)) = 0
    rw [Fintype.sum_prod_type]
    have ALG (i : Fin 3) (ω : History n) :
        (prior b i * productMass (prior b) n ω) * (observed i - difference b + centeredSum b n ω)
        = (prior b i * (observed i - difference b)) * productMass (prior b) n ω +
          prior b i * (productMass (prior b) n ω * centeredSum b n ω) := by ring
    simp only [ALG, Finset.sum_add_distrib, ← Finset.mul_sum, productMass_sum,
      prior_mass_one hb, one_pow, ih, mul_one, mul_zero, add_zero]
    exact centered_observed_mean hb

lemma centered_second {b : ℝ} (hb : Admissible b) (n : ℕ) :
    (∑ ω : History n, productMass (prior b) n ω * centeredSum b n ω ^ 2) ≤ n := by
  induction n with
  | zero => simp [History, historyFintype, centeredSum, productMass]
  | succ n ih =>
    change (∑ ω : Fin 3 × History n, (prior b ω.1 * productMass (prior b) n ω.2) *
      (observed ω.1 - difference b + centeredSum b n ω.2)^2) ≤ _
    rw [Fintype.sum_prod_type]
    have ALG (i : Fin 3) (ω : History n) :
        (prior b i * productMass (prior b) n ω) * (observed i - difference b + centeredSum b n ω)^2
        = (prior b i * (observed i - difference b)^2) * productMass (prior b) n ω +
          (2 * prior b i * (observed i - difference b)) *
            (productMass (prior b) n ω * centeredSum b n ω) +
          prior b i * (productMass (prior b) n ω * centeredSum b n ω ^ 2) := by ring
    simp only [ALG, Finset.sum_add_distrib, ← Finset.mul_sum, productMass_sum,
      prior_mass_one hb, one_pow, centered_first hb, mul_one, mul_zero, add_zero, ← Finset.sum_mul,
      prior_mass_one hb, one_mul]
    push_cast
    linarith [centered_observed_second hb]

lemma finite_abs_second {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ps : ∑ i, p i = 1) :
    (∑ i, p i * |x i|) ^ 2 ≤ ∑ i, p i * (x i) ^ 2 := by
  let m : ℝ := ∑ i, p i * |x i|
  have non : 0 ≤ ∑ i, p i * (|x i| - m)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  have eq (i : Ω) : p i * (|x i| - m)^2 =
      p i * (x i)^2 - 2 * m * (p i * |x i|) + p i * m^2 := by
    linear_combination p i * sq_abs (x i)
  simp_rw [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ps, one_mul] at non
  change 0 ≤ (∑ i, p i * x i ^ 2) - 2 * m * m + m^2 at non
  change m ^ 2 ≤ _
  nlinarith

lemma empirical_abs_error {b : ℝ} (hb : Admissible b) {n : ℕ} (hn : 0 < n) :
    (∑ ω : History n, productMass (prior b) n ω *
      |sampleSum n ω / (n : ℝ) - difference b|) ≤ 1 / Real.sqrt (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ps : ∑ ω : History n, productMass (prior b) n ω = 1 := by simp [productMass_sum, prior_mass_one hb]
  have ppos (ω : History n) : 0 ≤ productMass (prior b) n ω :=
    (productMass_pos (fun i => by linarith [prior_coordinate_pos hb i]) n ω).le
  let m := ∑ ω : History n, productMass (prior b) n ω * |centeredSum b n ω|
  have mpos : 0 ≤ m := Finset.sum_nonneg (fun ω _ => mul_nonneg (ppos ω) (abs_nonneg _))
  have m2 : m^2 ≤ (n : ℝ) :=
    (finite_abs_second (productMass (prior b) n) (centeredSum b n) ppos ps).trans (centered_second hb n)
  have sq := Real.sq_sqrt (le_of_lt hn')
  have rt := Real.sqrt_pos.2 hn'
  have m_le : m ≤ Real.sqrt (n : ℝ) := by
    apply (sq_le_sq₀ mpos rt.le).1
    rw [sq]
    exact m2
  have eq (ω : History n) : sampleSum n ω / (n : ℝ) - difference b = centeredSum b n ω / (n : ℝ) := by
    rw [centeredSum_formula, sub_div]
    field_simp [ne_of_gt hn']
  simp_rw [eq, abs_div, abs_of_pos hn', ← mul_div_assoc, ← Finset.sum_div]
  change m / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ)
  apply (div_le_div_iff₀ hn' rt).2
  have mh := mul_le_mul_of_nonneg_right m_le rt.le
  nlinarith

def empiricalRule : ChoiceRule := fun n ω =>
  if 0 ≤ sampleSum n ω / (n : ℝ) then thirdScheme else secondScheme

lemma wrong_choice_bound (b est : ℝ) :
    oracle b - payoff b (if 0 ≤ est then thirdScheme else secondScheme) ≤ |est - difference b| / 4 := by
  by_cases h : 0 ≤ est
  · rw [if_pos h]
    by_cases hd : 0 ≤ difference b
    · have hm : (2 / 3) * μ₂ b ≤ μ₃ b := by dsimp [difference] at hd; linarith
      simp only [oracle, payoff, thirdScheme, max_eq_right hm]
      linarith [abs_nonneg (est - difference b)]
    · have hm : μ₃ b ≤ (2 / 3) * μ₂ b := by dsimp [difference] at hd; linarith
      simp only [oracle, payoff, thirdScheme, max_eq_left hm]
      have := le_abs_self (est - difference b)
      unfold difference at this ⊢
      linarith
  · rw [if_neg h]
    by_cases hd : 0 ≤ difference b
    · have hm : (2 / 3) * μ₂ b ≤ μ₃ b := by dsimp [difference] at hd; linarith
      simp only [oracle, payoff, secondScheme, max_eq_right hm]
      have := neg_le_abs (est - difference b)
      unfold difference at this ⊢
      linarith
    · have hm : μ₃ b ≤ (2 / 3) * μ₂ b := by dsimp [difference] at hd; linarith
      simp only [oracle, payoff, secondScheme, max_eq_left hm]
      linarith [abs_nonneg (est - difference b)]

lemma empirical_round_bound {b : ℝ} (hb : Admissible b) {n : ℕ} (hn : 0 < n) :
    roundRegret b n empiricalRule ≤ 1 / (4 * Real.sqrt (n : ℝ)) := by
  have A : roundRegret b n empiricalRule ≤
      ∑ ω : History n, (productMass (prior b) n ω *
        |sampleSum n ω / (n : ℝ) - difference b|) / 4 := by
    unfold roundRegret
    apply Finset.sum_le_sum
    intro ω _
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left (wrong_choice_bound _ _)
    exact (productMass_pos (fun i => by linarith [prior_coordinate_pos hb i]) n ω).le
  rw [← Finset.sum_div] at A
  have h := div_le_div_of_nonneg_right (empirical_abs_error hb hn) (by norm_num : (0 : ℝ) ≤ 4)
  have he : 1 / Real.sqrt (n : ℝ) / 4 = 1 / (4 * Real.sqrt (n : ℝ)) := by
    rw [div_div, mul_comm (Real.sqrt (n : ℝ)) 4]
  exact A.trans (h.trans_eq he)

lemma first_round_bound {b : ℝ} (hb : Admissible b) : roundRegret b 0 empiricalRule ≤ 1 / 4 := by
  simp [roundRegret, History, historyFintype, empiricalRule, productMass, sampleSum]
  have vb : |difference b| ≤ 1 := by
    obtain ⟨pa, pb, pc⟩ := prior_pos hb
    have S := prior_sum hb
    unfold difference
    apply abs_le.mpr
    constructor <;> linarith
  have H := wrong_choice_bound b 0
  simp only [le_refl, if_true, zero_sub, abs_neg] at H
  linarith

lemma root_increment {n : ℕ} (hn : 0 < n) :
    1 / (4 * Real.sqrt (n : ℝ)) ≤
      (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) / 2 := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have nd : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have R := Real.sqrt_pos.2 np
  have Q : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have r1 := Real.sq_sqrt np.le
  have r2 := Real.sq_sqrt (sub_nonneg.mpr nd)
  apply (div_le_iff₀ (by positivity : 0 < 4 * Real.sqrt (n : ℝ))).2
  nlinarith [mul_nonneg (sub_nonneg.mpr Q) (sub_nonneg.mpr Q)]

/-- A concrete matching upper bound for the finite compact-family choice-rule model. -/
theorem compact_family_upper_bound {b : ℝ} (hb : Admissible b) (T : ℕ) :
    totalRegret b T empiricalRule ≤ 1 / 4 + Real.sqrt (T : ℝ) / 2 := by
  have stronger (n : ℕ) : totalRegret b (n+1) empiricalRule ≤
      1/4 + Real.sqrt (n : ℝ) / 2 := by
    induction n with
    | zero => simpa [totalRegret, Finset.sum_range_succ] using first_round_bound hb
    | succ n ih =>
      have Cp := empirical_round_bound hb (Nat.succ_pos n)
      have Ip := root_increment (Nat.succ_pos n)
      have casting : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
      rw [casting] at Ip
      unfold totalRegret at ⊢
      rw [Finset.sum_range_succ]
      change totalRegret b (n+1) empiricalRule + roundRegret b (n+1) empiricalRule ≤ _
      linarith
  cases T with
  | zero => simp [totalRegret]
  | succ n =>
    have H := stronger n
    have M := Real.sqrt_le_sqrt (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    linarith

#print axioms common_response
#print axioms finite_signal_optimum
#print axioms measurable_signal_upper
#print axioms compact_family_lower_bound
#print axioms compact_family_upper_bound

end
end JointPriorBiasPersuasion




