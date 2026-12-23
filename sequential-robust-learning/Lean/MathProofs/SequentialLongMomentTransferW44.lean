import MathProofs.SequentialLongMomentW44Bound
import MathProofs.SequentialLongMomentW44Weighted
open scoped Topology BigOperators
open MeasureTheory Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3000000

private theorem rationalPanelRule_polynomial_eq_w44 (b : ℕ → ℝ) (n : ℕ) :
    rationalPanelRule (panelPolynomial b n) =
      ∑ m ∈ Finset.range n, b m*rationalPanelRule (fun x ↦ x^m) := by
  unfold rationalPanelRule panelPolynomial
  simp_rw [←Finset.sum_add_distrib,Finset.mul_sum,←mul_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem integral_panelPolynomial_eq_w44 (b : ℕ → ℝ) (n : ℕ) :
    (∫ x in (-1:ℝ)..1, panelPolynomial b n x) =
      ∑ m ∈ Finset.range n, b m*(∫ x in (-1:ℝ)..1, x^m) := by
  unfold panelPolynomial
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul]
  · intro m _
    exact ((continuous_const.mul (continuous_id.pow m)) :
      Continuous (fun x : ℝ ↦ b m*x^m)).intervalIntegrable _ _

def raNumW44 (m : ℕ) : ℝ := momentBoundW44 m

theorem moment_error_long_w44 {m : ℕ} (hm : m < 120) :
    |(∫ x in (-1:ℝ)..1, x^m) - rationalPanelRule (fun x ↦ x^m)| ≤ raNumW44 m := by
  rw [rationalPanelRule_pow,←exactPanelMoment_eq,abs_sub_comm]
  have h : (↑|rationalPanelMoment m-exactPanelMoment m| : ℝ) ≤ raNumW44 m :=
    Rat.cast_le.mpr (longMomentBound_w44 m hm)
  simpa using h

theorem weightedMoment_real_w44 :
    (∑ m ∈ Finset.range 120, (4/5:ℝ)^m*raNumW44 m) ≤ (5:ℝ)/10^12 := by
  have h : ((∑ m ∈ Finset.range 120, weightedMomentW44 m : ℚ):ℝ) ≤
      (((5:ℚ)/10^12):ℝ) := by
    exact_mod_cast weightedMoment_sum_w44
  convert h using 1
  · push_cast
    simp only [weightedMomentW44,raNumW44,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
      Rat.cast_ofNat,mul_comm]

theorem rationalPanelRule_polynomial_error_long_w44 (b : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ m < 120, |b m| ≤ M*(4/5:ℝ)^m) :
    |(∫ x in (-1:ℝ)..1, panelPolynomial b 120 x) -
      rationalPanelRule (panelPolynomial b 120)| ≤ 5*M/10^12 := by
  rw [integral_panelPolynomial_eq_w44,rationalPanelRule_polynomial_eq_w44,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ m ∈ Finset.range 120, (M*(4/5:ℝ)^m)*raNumW44 m := by
      apply Finset.sum_le_sum
      intro m hm
      rw [←mul_sub,abs_mul]
      exact mul_le_mul (h m (Finset.mem_range.mp hm)) (moment_error_long_w44 (Finset.mem_range.mp hm))
        (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left weightedMoment_real_w44 hM]

theorem rationalPanelRule_error_of_polynomial_long_w44 {f : ℝ → ℝ} (b : ℕ → ℝ)
    (hf : IntervalIntegrable f volume (-1:ℝ) 1)
    {M ε : ℝ} (hM : 0 ≤ M) (hb : ∀ m < 120, |b m| ≤ M*(4/5:ℝ)^m)
    (hp : ∀ x ∈ Icc (-1:ℝ) 1, |f x-panelPolynomial b 120 x| ≤ ε) :
    |(∫ x in (-1:ℝ)..1, f x) - rationalPanelRule f| ≤ 4*ε+5*M/10^12 := by
  let p := panelPolynomial b 120
  let I (f : ℝ → ℝ) := ∫ x in (-1:ℝ)..1, f x
  let Q := rationalPanelRule
  have hpI : IntervalIntegrable p volume (-1:ℝ) 1 := by
    apply Continuous.intervalIntegrable
    unfold p panelPolynomial
    fun_prop
  have h₁ : |I f-I p| ≤ 2*ε := by
    unfold I
    rw [←intervalIntegral.integral_sub hf hpI]
    have h' := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x ↦ f x-p x)
      (a := (-1:ℝ)) (b := 1) (C := ε) (by
        intro x hx
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
        exact hp x ⟨hx.1.le,hx.2⟩)
    have hNorm : |∫ x in (-1:ℝ)..1, f x-p x| ≤ ε*2 := by
      simpa only [Real.norm_eq_abs,show (1:ℝ)-(-1) = 2 by norm_num,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using h'
    linarith only [hNorm]
  have h₂ : |I p-Q p| ≤ 5*M/10^12 := rationalPanelRule_polynomial_error_long_w44 b hM hb
  have h₃ : |Q p-Q f| ≤ 2*ε := by
    rw [abs_sub_comm]
    exact rationalPanelRule_diff_le hp
  change |I f-Q f| ≤ _
  rw [show I f-Q f = (I f-I p)+(I p-Q p)+(Q p-Q f) by ring]
  exact (abs_add_le ..).trans ((add_le_add_right (abs_add_le ..) _).trans (by linarith only [h₁,h₂,h₃]))

#print axioms rationalPanelRule_error_of_polynomial_long_w44
end
end MathProofs.SequentialRobustLearning
