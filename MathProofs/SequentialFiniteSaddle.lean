import Mathlib.Tactic
import Mathlib.Analysis.Convex.Basic

/-! Derivative-free saddle step for finite squared-loss moment vectors. -/

open scoped BigOperators
noncomputable section
namespace MathProofs.SequentialFiniteSaddle

variable {ι : Type*} [Fintype ι]

abbrev Moments (ι : Type*) := (ι → ℝ) × (ι → ℝ) × ℝ

def mass (P : Moments ι) : ι → ℝ := P.1
def first (P : Moments ι) : ι → ℝ := P.2.1
def second (P : Moments ι) : ℝ := P.2.2

def report (P : Moments ι) (i : ι) : ℝ := first P i / mass P i

def risk (P : Moments ι) (d : ι → ℝ) : ℝ :=
  second P + ∑ i, (mass P i * (d i)^2 - 2 * first P i * d i)

def value (P : Moments ι) : ℝ := risk P (report P)

theorem risk_mix (P Q : Moments ι) (e : ℝ) (d : ι → ℝ) :
    risk ((1-e) • P + e • Q) d = (1-e) * risk P d + e * risk Q d := by
  let f (P : Moments ι) (i : ι) := mass P i * (d i)^2 - 2 * first P i * d i
  change (1-e) * second P + e * second Q + (∑ i, f ((1-e) • P + e • Q) i) =
    (1-e) * (second P + ∑ i, f P i) + e * (second Q + ∑ i, f Q i)
  have h : ∀ i, f ((1-e) • P + e • Q) i = (1-e) * f P i + e * f Q i := by
    intro i
    change ((1-e) * mass P i + e * mass Q i) * (d i)^2 -
      2*((1-e)*first P i + e*first Q i)*d i = _
    dsimp [f]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem risk_eq_value_add (P : Moments ι) (d : ι → ℝ)
    (hpos : ∀ i, 0 < mass P i) :
    risk P d = value P + ∑ i, (first P i - mass P i * d i)^2 / mass P i := by
  rw [value, risk, risk, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold report
  field_simp [(hpos i).ne']
  ring

theorem risk_ge_value (P : Moments ι) (d : ι → ℝ) (hpos : ∀ i, 0 < mass P i) :
    value P ≤ risk P d := by
  rw [risk_eq_value_add _ _ hpos]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (hpos i).le)

theorem risk_eq_value_iff (P : Moments ι) (d : ι → ℝ) (hpos : ∀ i, 0 < mass P i) :
    risk P d = value P ↔ d = report P := by
  constructor
  · intro he
    rw [risk_eq_value_add _ _ hpos, add_eq_left] at he
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      div_nonneg (sq_nonneg (first P i - mass P i * d i)) (hpos i).le).mp he
    funext i
    have hi := hzero i (Finset.mem_univ i)
    have hnum : first P i - mass P i * d i = 0 := by
      rcases div_eq_zero_iff.mp hi with hs | h
      · nlinarith [sq_nonneg (first P i - mass P i * d i)]
      · exact False.elim ((hpos i).ne' h)
    exact (eq_div_iff (hpos i).ne').2 (by linarith [hnum, mul_comm (d i) (mass P i)])
  · rintro rfl
    rfl

theorem maximizer_is_saddle (K : Set (Moments ι)) (hK : Convex ℝ K) {P : Moments ι}
    (hP : P ∈ K) (hmax : ∀ Q ∈ K, value Q ≤ value P)
    (hpos : ∀ i, 0 < mass P i) (hn : ∀ Q ∈ K, ∀ i, 0 ≤ mass Q i) :
    (∀ Q ∈ K, risk Q (report P) ≤ value P) ∧
    (∀ d, value P ≤ risk P d) ∧
    (∀ d, risk P d = value P → d = report P) := by
  refine ⟨?_, fun d ↦ risk_ge_value P d hpos, fun d ↦
    (risk_eq_value_iff P d hpos).mp⟩
  intro Q hQ
  let C : ℝ := ∑ i, 2 * (first Q i - mass Q i * report P i)^2 / mass P i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hpos i).le
  by_contra! hgap
  let e : ℝ := min (1/2) ((risk Q (report P) - value P) / (2*(C+1)))
  have he : 0 < e := lt_min (by norm_num)
    (div_pos (sub_pos.mpr hgap) (by positivity))
  have heh : e ≤ 1/2 := min_le_left _ _
  let R : Moments ι := (1-e) • P + e • Q
  have hR : R ∈ K := hK hP hQ (by linarith) he.le (by ring)
  have hml (i : ι) : mass P i / 2 ≤ mass R i := by
    change _ ≤ (1-e) * mass P i + e * mass Q i
    nlinarith [mul_nonneg he.le (hn Q hQ i),
      mul_nonneg (sub_nonneg.mpr heh) (hpos i).le]
  have hmr (i : ι) : 0 < mass R i := lt_of_lt_of_le (div_pos (hpos i) (by norm_num)) (hml i)
  have hdiff (i : ι) : first R i - mass R i * report P i =
      e * (first Q i - mass Q i * report P i) := by
    have hp : mass P i * report P i = first P i := by
      unfold report
      field_simp [(hpos i).ne']
    change (1-e) * first P i + e * first Q i -
      ((1-e) * mass P i + e * mass Q i) * report P i = _
    rw [add_mul, mul_assoc, hp]
    ring
  have hsum : (∑ i, (first R i - mass R i * report P i)^2 / mass R i) ≤ e^2 * C := by
    rw [show C = _ from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hdiff, mul_pow, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [show 2 * (first Q i - mass Q i * report P i)^2 / mass P i =
      (first Q i - mass Q i * report P i)^2 / (mass P i / 2) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (div_pos (hpos i) (by norm_num)) (hml i)
  have hh := risk_eq_value_add R (report P) hmr
  have hm := risk_mix P Q e (report P)
  change risk R (report P) = _ at hm
  change risk R (report P) = (1-e) * value P + e * risk Q (report P) at hm
  have hlin : e * (risk Q (report P) - value P) ≤ e^2 * C := by
    linarith [hmax R hR]
  have hlt : e * C < risk Q (report P) - value P := by
    have hcap : e ≤ (risk Q (report P) - value P) / (2*(C+1)) := min_le_right _ _
    have hh' := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp hcap
    nlinarith [mul_nonneg he.le hC]
  nlinarith [mul_pos he (sub_pos.mpr hlt)]

end MathProofs.SequentialFiniteSaddle
