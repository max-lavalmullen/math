import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
abbrev Bundle (I : Type*) := I → Bool
abbrev Law (I : Type*) := Bundle I → ℝ
variable {I : Type*} [Fintype I] [DecidableEq I]
def bit (b : Bool) : ℝ := if b = true then 1 else 0
def empty : Bundle I := fun _ => false
def union (S T : Bundle I) : Bundle I := fun i => S i || T i
def inter (S T : Bundle I) : Bundle I := fun i => S i && T i

def included (S T : Bundle I) : Prop :=
  ∀ i, S i = true → T i = true

def Admissible (f : Bundle I → ℝ) : Prop :=
  (∀ S, 0 ≤ f S) ∧
  (∀ S T, included S T → f S ≤ f T) ∧
  (∀ S T, f (union S T) + f (inter S T) ≤ f S + f T)

def expect (p : Law I) (f : Bundle I → ℝ) : ℝ := ∑ S, p S * f S

def marginal (p : Law I) (i : I) : ℝ := expect p (fun S => bit (S i))
def pairMoment (p : Law I) (i j : I) : ℝ := expect p (fun S => bit (S i && S j))

structure HasMarginals (p : Law I) (x : I → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ p S
  mass : ∑ S, p S = 1
  first : ∀ i, marginal p i = x i

/-- Distinct pairs, rather than only pairs with `i < j`; symmetry makes the
two conventions identical. -/
structure IsPI (q : Law I) (x : I → ℝ) : Prop extends HasMarginals q x where
  pair : ∀ i j, i ≠ j → pairMoment q i j = x i * x j

theorem expect_shift (p : Law I) (x : I → ℝ) (hp : HasMarginals p x)
    (f : Bundle I → ℝ) (c : ℝ) :
    expect p (fun S => f S - c) = expect p f - c := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.mass, one_mul]

theorem normalized_admissible {f : Bundle I → ℝ} (hf : Admissible f) :
    Admissible (fun S => f S - f empty) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S
    exact sub_nonneg.mpr (hf.2.1 empty S (by simp [included, empty]))
  · intro S T hST
    exact sub_le_sub_right (hf.2.1 S T hST) _
  · intro S T
    linarith only [hf.2.2 S T]

def dirac (T : Bundle I) : Law I := fun S => if S = T then 1 else 0

theorem expect_dirac (T : Bundle I) (f : Bundle I → ℝ) :
    expect (dirac T) f = f T := by
  classical
  unfold expect dirac
  simp [ite_mul]

theorem expect_add (p q : Law I) (f : Bundle I → ℝ) :
    expect (fun S => p S + q S) f = expect p f + expect q f := by
  simp [expect, add_mul, Finset.sum_add_distrib]

theorem expect_scale (p : Law I) (c : ℝ) (f : Bundle I → ℝ) :
    expect (fun S => c * p S) f = c * expect p f := by
  simp [expect, mul_assoc, Finset.mul_sum]

theorem expect_const_one (p : Law I) :
    expect p (fun _ => 1) = ∑ S, p S := by simp [expect]

theorem dirac_nonneg (S T : Bundle I) : 0 ≤ dirac T S := by
  unfold dirac
  split <;> norm_num

def single (i : I) : Bundle I := fun j => decide (j = i)
/-- A finite-set interpretation of a membership vector. -/
def carrier (S : Bundle I) : Finset I := Finset.univ.filter (fun i => S i = true)

/-- The membership vector of a finite subset. -/
def bits (A : Finset I) : Bundle I := fun i => decide (i ∈ A)

theorem bits_carrier (S : Bundle I) : bits (carrier S) = S := by
  funext i
  cases h : S i <;> simp [bits, carrier, h]

theorem bits_insert (i : I) (A : Finset I) : bits (insert i A) = union (single i) (bits A) := by
  funext j
  by_cases hji : j = i <;> by_cases hjA : j ∈ A <;>
    simp [bits, single, union, hji, hjA]

theorem bits_inter_single (A : Finset I) (i : I) (hi : i ∉ A) :
    inter (single i) (bits A) = empty := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [inter, single, bits, empty, hi]
  · simp [inter, single, bits, empty, hji]

/-- Normalized submodularity gives the pointwise modular upper envelope. -/
theorem normalized_subadditive {f : Bundle I → ℝ}
    (hf : Admissible f) (h0 : f empty = 0) (A : Finset I) :
    f (bits A) ≤ ∑ i ∈ A, f (single i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have he : bits (I:=I) ∅ = empty := by funext i; simp [bits, empty]
    simp [he, h0]
  | @insert i A hi ih =>
    rw [bits_insert, Finset.sum_insert hi]
    have hsub := hf.2.2 (single i) (bits A)
    rw [bits_inter_single A i hi, h0, add_zero] at hsub
    linarith only [hsub, ih]

theorem normalized_expect_upper {f : Bundle I → ℝ} {p : Law I} {x : I → ℝ}
    (hf : Admissible f) (h0 : f empty = 0) (hp : HasMarginals p x) :
    expect p f ≤ ∑ i, x i * f (single i) := by
  have point (S : Bundle I) : f S ≤ ∑ i, bit (S i) * f (single i) := by
    have he := normalized_subadditive hf h0 (carrier S)
    rw [bits_carrier] at he
    unfold carrier at he
    rw [Finset.sum_filter] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    cases h : S i <;> simp [bit, h]
  unfold expect
  calc
    (∑ S, p S * f S) ≤ ∑ S, p S * (∑ i, bit (S i) * f (single i)) :=
      Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (point S) (hp.nonneg S))
    _ = ∑ i, x i * f (single i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hp.first i]
      simp only [marginal, expect, Finset.sum_mul, mul_assoc]

/-- Hitting a target set of coordinates. -/
def hit (A : Finset I) (S : Bundle I) : ℝ :=
  if ∃ i ∈ A, S i = true then 1 else 0

theorem hit_nonneg (A : Finset I) (S : Bundle I) : 0 ≤ hit A S := by
  unfold hit
  split <;> norm_num

theorem hit_eq_one_of {A : Finset I} {S : Bundle I} {i : I}
    (hi : i ∈ A) (hS : S i = true) : hit A S = 1 := by
  unfold hit
  rw [if_pos ⟨i, hi, hS⟩]

/-- A finite layer-cake argument.  Subtract the lowest weight on the
current support and repeat on the smaller support.  No integral is needed. -/
theorem weighted_hit_lower {q : Law I} {x : I → ℝ}
    {r : ℝ}
    (hq : ∀ S, 0 ≤ q S)
    (hhit : ∀ A : Finset I, r * (∑ i ∈ A, x i) ≤ expect q (hit A))
    (A : Finset I) (a : I → ℝ) (f : Bundle I → ℝ)
    (ha : ∀ i ∈ A, 0 ≤ a i) (hf : ∀ S, 0 ≤ f S)
    (hfa : ∀ S, ∀ i ∈ A, S i = true → a i ≤ f S) :
    r * (∑ i ∈ A, x i * a i) ≤ expect q f := by
  classical
  induction hm : A.card using Nat.strong_induction_on generalizing A a f with
  | h n ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image A a hA
      let b : ℝ := a j
      let A' := A.erase j
      let a' : I → ℝ := fun i => a i - b
      let f' : Bundle I → ℝ := fun S => f S - b * hit A S
      have hb : 0 ≤ b := ha j hj
      have hcard : A'.card < n := by
        rw [← hm]
        exact Finset.card_erase_lt_of_mem hj
      have h' : r * (∑ i ∈ A', x i * a' i) ≤ expect q f' := by
        apply ih A'.card hcard A' a' f'
        · intro i hi
          exact sub_nonneg.mpr (hmin i (Finset.mem_of_mem_erase hi))
        · intro S
          unfold f' hit
          split
          next h =>
            obtain ⟨i, hi, hS⟩ := h
            have hh := hfa S i hi hS
            have hbi := hmin i hi
            change b ≤ a i at hbi
            nlinarith only [hh, hbi]
          next => simpa using hf S
        · intro S i hi hS
          have hiA := Finset.mem_of_mem_erase hi
          unfold f' a'
          rw [hit_eq_one_of hiA hS, mul_one]
          exact sub_le_sub_right (hfa S i hiA hS) _
        · rfl
      have he' : expect q f' = expect q f - b * expect q (hit A) := by
        unfold f' expect
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro S _
        ring
      have hs' : (∑ i ∈ A', x i * a' i) =
          (∑ i ∈ A, x i * a i) - b * (∑ i ∈ A, x i) := by
        have hz : x j * (a j - b) = 0 := by simp [b]
        have hsum :=
          Finset.sum_erase_add A (fun i => x i * (a i - b)) hj
        change (∑ i ∈ A', x i * (a i - b)) + _ =
          ∑ i ∈ A, x i * (a i - b) at hsum
        dsimp only at hsum
        rw [hz, add_zero] at hsum
        change (∑ i ∈ A', x i * (a i - b)) = _
        rw [hsum]
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs', he'] at h'
      have hmul := mul_le_mul_of_nonneg_left (hhit A) hb
      linarith only [h', hmul]
    · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      simp only [Finset.sum_empty, mul_zero]
      unfold expect
      have h : 0 ≤ ∑ S, q S * f S :=
        Finset.sum_nonneg (fun S _ => mul_nonneg (hq S) (hf S))
      linarith only [h]


/-- Pointwise hit guarantees simultaneously compare against every admissible
objective; the witness is chosen before seeing the objective. -/
theorem compare_of_hit {p q : Law I} {x : I → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hp : HasMarginals p x) (hq : HasMarginals q x)
    (hitbound : ∀ A : Finset I, r*(∑ i ∈ A,x i)≤expect q (hit A))
    (f : Bundle I → ℝ) (hf : Admissible f) (h0 : f empty=0) :
    r*expect p f ≤ expect q f := by
  apply (mul_le_mul_of_nonneg_left (normalized_expect_upper hf h0 hp) hr).trans
  have h := weighted_hit_lower hq.nonneg hitbound Finset.univ (fun i => f (single i)) f
    (fun i _ => hf.1 _) hf.1 (fun S i _ hSi => hf.2.1 _ _ (by
      intro j hj
      have this : j=i := by simpa [single] using hj
      rwa [this]))
  exact h

#print axioms compare_of_hit
end
end MathProofs.CorrelationGapFinite
