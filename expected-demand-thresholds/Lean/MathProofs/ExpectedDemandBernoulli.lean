import MathProofs.ExpectedDemand
import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Link between the checked Bernoulli polynomial and actual independent random variables. -/
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators
namespace ExpectedDemand
noncomputable section

def boolMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def bitN (b : Bool) : ℕ := if b then 1 else 0

def boolCount {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ i, bitN (b i)

theorem bernCount_to_joint_sum {n : ℕ} (p : Fin n → ℝ) (f : ℕ → ℝ) :
    bernCount (List.ofFn p) f =
      ∑ b : Fin n → Bool, (∏ i, boolMass (p i) (b i)) * f (boolCount b) := by
  classical
  induction n generalizing f with
  | zero =>
    simp [bernCount, boolCount]
  | succ n ih =>
    let equiv : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) :=
      Fin.consEquiv (fun _ => Bool)
    rw [← Equiv.sum_comp equiv]
    simp only [Fintype.sum_prod_type]
    have he (z : Bool) (r : Fin n → Bool) : equiv (z,r) = Fin.cons z r := rfl
    simp only [he, boolCount, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [List.ofFn_succ, bernCount_cons, ih, ih]
    simp only [Fintype.sum_bool, bitN, Bool.false_eq_true, if_false, if_true, Bool.coe_true,
      true_iff, Nat.zero_add, Nat.one_add]
    simp only [boolMass, Bool.false_eq_true, if_false, if_true, Bool.coe_true, true_iff,
      ← mul_assoc, Finset.mul_sum]
    simp only [boolCount, bitN, Nat.succ_eq_add_one, Nat.add_comm]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem joint_bool_law {n : ℕ} {B : Fin n → Ω → Bool}
    (hB : ∀ i, Measurable (B i)) (hI : iIndepFun B μ)
    (b : Fin n → Bool) :
    (μ.map (fun ω i => B i ω)).real {b} =
      ∏ i, boolMass (μ.real (B i ⁻¹' {true})) (b i) := by
  classical
  have hf : Measurable (fun ω i => B i ω) := measurable_pi_lambda _ hB
  have hpre : (fun ω i => B i ω) ⁻¹' {b} = ⋂ i ∈ (Finset.univ : Finset (Fin n)), B i ⁻¹' {b i} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, Finset.mem_univ, forall_true_left]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  simp only [measureReal_def]
  rw [Measure.map_apply hf (measurableSet_singleton b), hpre,
    hI.measure_inter_preimage_eq_mul _ (fun i _ => measurableSet_singleton (b i)),
    ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  cases hb : b i
  · have hfalse : (B i ⁻¹' ({false} : Set Bool)) = (B i ⁻¹' ({true} : Set Bool))ᶜ := by
      ext ω
      simp only [mem_preimage,mem_compl_iff,mem_singleton_iff]
      cases B i ω <;> simp
    have hc := measureReal_add_measureReal_compl (μ := μ)
      ((hB i) (measurableSet_singleton true))
    rw [measureReal_univ_eq_one, ← hfalse] at hc
    simp only [hb,boolMass,Bool.false_eq_true,if_false]
    rw [measureReal_def, measureReal_def] at hc
    linarith only [hc]
  · simp [hb,boolMass]

theorem integral_boolCount_eq_bernCount {n : ℕ} {B : Fin n → Ω → Bool}
    (hB : ∀ i, Measurable (B i)) (hI : iIndepFun B μ) (f : ℕ → ℝ) :
    (∫ ω, f (boolCount (fun i => B i ω)) ∂μ) =
      bernCount (List.ofFn (fun i => μ.real (B i ⁻¹' {true}))) f := by
  let T : Ω → (Fin n → Bool) := fun ω i => B i ω
  have hT : Measurable T := measurable_pi_lambda _ hB
  let g : (Fin n → Bool) → ℝ := fun b => f (boolCount b)
  have hg : Measurable g := Measurable.of_discrete
  have hfi : Integrable g (μ.map T) := Integrable.of_finite
  change (∫ ω, g (T ω) ∂μ) = _
  rw [← integral_map hT.aemeasurable hg.aestronglyMeasurable, integral_fintype g hfi,
    bernCount_to_joint_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_eq_mul, joint_bool_law hB hI b]

#print axioms bernCount_to_joint_sum
#print axioms integral_boolCount_eq_bernCount
end
end ExpectedDemand
