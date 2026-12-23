import MathProofs.ExpectedDemandCountLink

/-! Formalization of the paper's lower bound for the actual stochastic rule. -/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace ExpectedDemand
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_threshold_lower_bound {m : ℕ} {Z : Fin (m+1) → Ω → ℝ × ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hI : iIndepFun Z μ)
    (hXi : ∀ i, Integrable (fun ω => (Z i ω).1) μ)
    (hXn : ∀ ω i, 0 ≤ (Z i ω).1)
    {t η : ℝ} (ht : 0 ≤ t)
    (k ell : ℕ) (hk : 0 < k) (hEll : 0 < ell)
    (hEllN : ell ≤ Fintype.card (Fin (m+1)))
    (s : ℝ) (hs : (∫ ω, ((realizedQualifiers Z t η ω).card : ℝ) ∂μ) = s)
    (hs0 : 0 ≤ s) (hs1 : s ≤ m+1) :
    min (utilizationFloor (m+1) k s)
        ((ell : ℝ)/k * admissionFloor m k (min s m))
      * (∫ ω, topSum (fun i => (Z i ω).1) ell hEllN / (ell : ℝ) ∂μ)
      ≤ (∫ ω, orderAverage (realizedQualifiers Z t η ω) (fun i => (Z i ω).1) k / (k : ℝ) ∂μ) := by
  let e (i : Fin (m+1)) := ∫ ω, max ((Z i ω).1 - t) 0 ∂μ
  let U := utilizationFloor (m+1) k s
  let L := admissionFloor m k (min s m)
  have hene (i : Fin (m+1)) : 0 ≤ e i :=
    integral_nonneg (fun ω => le_max_right _ _)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hEll' : (0 : ℝ) < ell := by exact_mod_cast hEll
  have hU : 0 ≤ U := by
    unfold U utilizationFloor
    apply bernCount_nonneg _ (fun d => div_nonneg (Nat.cast_nonneg _) hk'.le)
    intro x hx
    have hp := List.eq_of_mem_replicate hx
    have hm : 0 < ((m+1 : ℕ) : ℝ) := by positivity
    rw [hp]
    exact ⟨div_nonneg hs0 hm.le, (div_le_one hm).2 (by push_cast; exact hs1)⟩
  have hL : 0 ≤ L := by
    obtain ⟨r,hr⟩ := exists_minimizer m (min s m) (admission k)
      (exists_feasible m (min s m) (le_min hs0 (Nat.cast_nonneg _)) (min_le_right _ _))
    rw [show L = bernCount r (admission k) from admissionFloor_eq_at_min hr]
    exact bernCount_nonneg _ (fun d => le_min zero_le_one
      (div_nonneg hk'.le (by positivity))) _ hr.1.2.2
  have hH := integral_topAverage_threshold_excess μ (fun i ω => (Z i ω).1)
    (fun i => measurable_fst.comp (hZ i)) hXi hXn ell hEllN hEll t
  have hW : t * U + (∑ i,e i) * L / (k : ℝ) ≤
      ∫ ω, orderAverage (realizedQualifiers Z t η ω) (fun i => (Z i ω).1) k / (k : ℝ) ∂μ := by
    rw [integrated_threshold_payoff hZ hI hXi t η k hk]
    have hutil : U ≤ ∫ ω, utilization k (realizedQualifiers Z t η ω).card ∂μ :=
      (stochastic_count_bounds hZ hI t η k hk (0 : Fin (m+1)) s hs).1
    apply add_le_add (mul_le_mul_of_nonneg_left hutil ht)
    apply div_le_div_of_nonneg_right _ hk'.le
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (stochastic_count_bounds hZ hI t η k hk i s hs).2 (hene i)
  exact two_coefficient_lower_bound _ _ t (∑ i, e i) k ell U L ht
    (Finset.sum_nonneg fun i _ => hene i) hk' hEll' hU hL hH hW

#print axioms finite_threshold_lower_bound
end
end ExpectedDemand
