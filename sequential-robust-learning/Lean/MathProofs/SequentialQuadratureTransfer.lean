import MathProofs.SequentialRationalQuadratureRule
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Transfer a uniform polynomial approximation through the exact rational
rule and the interval integral. No floating-point weights enter. -/
open scoped Topology BigOperators
open MeasureTheory Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def positivePanelNode (j : Fin 10) : ℝ := positivePanelNodeQ j
def positivePanelWeight (j : Fin 10) : ℝ := positivePanelWeightQ j

theorem positivePanelNode_mem (j : Fin 10) : positivePanelNode j ∈ Icc (-1:ℝ) 1 := by
  have h : (0:ℝ) < positivePanelNode j ∧ positivePanelNode j < 1 := by
    unfold positivePanelNode
    exact ⟨by exact_mod_cast (positivePanelNodeQ_valid j).1,
      by exact_mod_cast (positivePanelNodeQ_valid j).2⟩
  exact ⟨by linarith [h.1],h.2.le⟩

theorem negativePanelNode_mem (j : Fin 10) : -positivePanelNode j ∈ Icc (-1:ℝ) 1 := by
  have h := positivePanelNode_mem j
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

theorem positivePanelWeight_pos (j : Fin 10) : 0 < positivePanelWeight j := by
  unfold positivePanelWeight
  exact_mod_cast positivePanelWeightQ_pos j

theorem positivePanelWeight_sum : (∑ j, positivePanelWeight j) = 1 := by
  simpa only [positivePanelWeight,Rat.cast_sum,Rat.cast_one] using
    congrArg (fun x : ℚ ↦ (x:ℝ)) positivePanelWeightQ_sum

def rationalPanelRule (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin 10, positivePanelWeight j*(f (positivePanelNode j)+f (-positivePanelNode j))

def panelPolynomial (b : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, b m * x^m

theorem rationalPanelRule_pow (m : ℕ) :
    rationalPanelRule (fun x ↦ x^m) = (rationalPanelMoment m : ℝ) := by
  simp [rationalPanelRule,rationalPanelMoment,positivePanelWeight,positivePanelNode,Rat.cast_sum]

theorem exactPanelMoment_eq (m : ℕ) : (exactPanelMoment m : ℝ) = ∫ x in (-1:ℝ)..1, x^m := by
  rw [integral_pow]
  simp [exactPanelMoment]

theorem rationalPanelRule_pow_error {m : ℕ} (hm : m < 40) :
    |(∫ x in (-1:ℝ)..1, x^m) - rationalPanelRule (fun x ↦ x^m)| ≤ (1:ℝ)/10^26 := by
  rw [rationalPanelRule_pow,←exactPanelMoment_eq,abs_sub_comm]
  have H : (↑|rationalPanelMoment m-exactPanelMoment m| : ℝ) ≤ ((↑(1 / 10^26 : ℚ)) : ℝ) :=
    Rat.cast_le.mpr (rationalPanelMoment_error ⟨m,hm⟩)
  simpa using H

theorem rationalPanelRule_diff_le {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Icc (-1:ℝ) 1, |f x-g x| ≤ ε) :
    |rationalPanelRule f-rationalPanelRule g| ≤ 2*ε := by
  unfold rationalPanelRule
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j : Fin 10, positivePanelWeight j*(2*ε) := by
      apply Finset.sum_le_sum fun j _ ↦ ?_
      rw [←mul_sub,abs_mul,abs_of_nonneg (positivePanelWeight_pos j).le]
      apply mul_le_mul_of_nonneg_left _ (positivePanelWeight_pos j).le
      rw [show f (positivePanelNode j)+f (-positivePanelNode j) -
          (g (positivePanelNode j)+g (-positivePanelNode j)) =
        (f (positivePanelNode j)-g (positivePanelNode j))+
          (f (-positivePanelNode j)-g (-positivePanelNode j)) by ring]
      exact (abs_add_le ..).trans (by linarith only [h _ (positivePanelNode_mem j),h _ (negativePanelNode_mem j)])
    _ = _ := by rw [←Finset.sum_mul,positivePanelWeight_sum,one_mul]

private theorem rationalPanelRule_polynomial_eq (b : ℕ → ℝ) (n : ℕ) :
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

private theorem integral_panelPolynomial_eq (b : ℕ → ℝ) (n : ℕ) :
    (∫ x in (-1:ℝ)..1, panelPolynomial b n x) =
      ∑ m ∈ Finset.range n, b m*(∫ x in (-1:ℝ)..1, x^m) := by
  unfold panelPolynomial
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul]
  · intro m _
    exact ((continuous_const.mul (continuous_id.pow m)) :
      Continuous (fun x : ℝ ↦ b m*x^m)).intervalIntegrable _ _

theorem rationalPanelRule_polynomial_error (b : ℕ → ℝ) {M : ℝ}
    (h : ∀ m < 40, |b m| ≤ M) :
    |(∫ x in (-1:ℝ)..1, panelPolynomial b 40 x) -
      rationalPanelRule (panelPolynomial b 40)| ≤ 40*M/10^26 := by
  rw [integral_panelPolynomial_eq,rationalPanelRule_polynomial_eq,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ m ∈ Finset.range 40, M*((1:ℝ)/10^26) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [←mul_sub,abs_mul]
      exact mul_le_mul (h m (Finset.mem_range.mp hm)) (rationalPanelRule_pow_error (Finset.mem_range.mp hm))
        (abs_nonneg _) ((abs_nonneg _).trans (h m (Finset.mem_range.mp hm)))
    _ = _ := by norm_num; ring

theorem rationalPanelRule_error_of_polynomial {f : ℝ → ℝ} (b : ℕ → ℝ)
    (hf : IntervalIntegrable f volume (-1:ℝ) 1)
    {M ε : ℝ} (hb : ∀ m < 40, |b m| ≤ M)
    (hp : ∀ x ∈ Icc (-1:ℝ) 1, |f x-panelPolynomial b 40 x| ≤ ε) :
    |(∫ x in (-1:ℝ)..1, f x) - rationalPanelRule f| ≤ 4*ε+40*M/10^26 := by
  let p := panelPolynomial b 40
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
  have h₂ : |I p-Q p| ≤ 40*M/10^26 := rationalPanelRule_polynomial_error b hb
  have h₃ : |Q p-Q f| ≤ 2*ε := by
    rw [abs_sub_comm]
    exact rationalPanelRule_diff_le hp
  change |I f-Q f| ≤ _
  rw [show I f-Q f = (I f-I p)+(I p-Q p)+(Q p-Q f) by ring]
  exact (abs_add_le ..).trans ((add_le_add_right (abs_add_le ..) _).trans (by linarith only [h₁,h₂,h₃]))

#print axioms rationalPanelRule_pow_error
#print axioms rationalPanelRule_error_of_polynomial
end
end MathProofs.SequentialRobustLearning
