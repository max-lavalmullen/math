import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators

abbrev Bundle (I : Type*) := I → Bool
abbrev Law (I : Type*) := Bundle I → ℝ

section Parity
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Changing one Boolean coordinate is an involutive bijection. -/
def toggle (j : I) (S : Bundle I) (i : I) : Bool :=
  if i = j then !S i else S i

theorem toggle_same (j : I) (S : Bundle I) : toggle j S j = !S j := by
  simp [toggle]

theorem toggle_other {j l : I} (h : l ≠ j) (S : Bundle I) :
    toggle j S l = S l := by simp [toggle, h]

theorem toggle_toggle (j : I) (S : Bundle I) : toggle j (toggle j S) = S := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [toggle_same, Bool.not_not]
  · simp only [toggle_other h]

def toggleEquiv (j : I) : Bundle I ≃ Bundle I where
  toFun := toggle j
  invFun := toggle j
  left_inv := toggle_toggle j
  right_inv := toggle_toggle j

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

def parity (S : Bundle I) : ℝ := ∏ i : I, sign (S i)

theorem parity_toggle (j : I) (S : Bundle I) :
    parity (toggle j S) = -parity S := by
  have hj : j ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  have eq :
      (∏ i ∈ (Finset.univ : Finset I).erase j, sign (toggle j S i)) =
      (∏ i ∈ (Finset.univ : Finset I).erase j, sign (S i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [toggle_other (Finset.mem_erase.mp hi).1]
  unfold parity
  rw [← Finset.prod_erase_mul _ (fun i => sign (toggle j S i)) hj,
      ← Finset.prod_erase_mul _ (fun i => sign (S i)) hj, eq, toggle_same, sign_not]
  ring

theorem parity_sum_mul_eq_zero (j : I) (f : Bundle I → ℝ)
    (hf : ∀ S, f (toggle j S) = f S) :
    ∑ S : Bundle I, parity S * f S = 0 := by
  have h := Equiv.sum_comp (toggleEquiv j) (fun S : Bundle I => parity S * f S)
  change (∑ S : Bundle I, parity (toggle j S) * f (toggle j S)) =
    (∑ S : Bundle I, parity S * f S) at h
  simp only [parity_toggle, hf, neg_mul, Finset.sum_neg_distrib] at h
  linarith only [h]

/-- For a proper set of coordinates, the parity perturbation integrates
to zero against every function depending only on those coordinates. -/
theorem parity_annihilates_proper_support (A : Finset I)
    (j : I) (hj : j ∉ A) (f : Bundle I → ℝ)
    (hf : ∀ S T : Bundle I, (∀ i ∈ A, S i = T i) → f S = f T) :
    ∑ S : Bundle I, parity S * f S = 0 := by
  apply parity_sum_mul_eq_zero j
  intro S
  apply hf
  intro i hi
  exact toggle_other (j := j) (l := i) (fun h => hj (h ▸ hi)) S

end Parity

#print axioms parity_toggle
#print axioms parity_annihilates_proper_support

end MathProofs.CorrelationGapAlmostIndependent
