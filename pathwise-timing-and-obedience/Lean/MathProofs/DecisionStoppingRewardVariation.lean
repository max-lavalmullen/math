import MathProofs.DecisionStoppingGeometricDateGame
namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset

/-- Two directional global oscillation bounds: information may increase
or decrease the feasible conditional value. -/
def DirectionalBounds {I X : Type*} [LinearOrder I]
    (a b : ℝ) (v : I → X → ℝ) : Prop :=
  ∀ i j x, v i x - v j x ≤
    if j < i then a else if i < j then b else 0

theorem reward_variation_transfer {X : Type*} (n : ℕ) (a b : ℝ)
    (AN : 0 ≤ a) (BP : 0 < b)
    (v w : Fin (n+1) → X → ℝ)
    (H : DirectionalBounds a b v)
    (WN : ∀ i x, 0 ≤ w i x) (WT : ∀ x, ∑ i, w i x = 1) (x : X) :
    (∑ i, w i x*v i x) - ∑ j, geoDate (a/b) j*v j x ≤
      b*(1-1/geoSum (a/b) n) := by
  obtain ⟨PN,PT,_,_,UP,_⟩ := geometric_date_saddle a b AN BP n
  have E : (∑ i, w i x*v i x) - ∑ j, geoDate (a/b) j*v j x =
      ∑ i, w i x * ∑ j, geoDate (a/b) j*(v i x-v j x) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, PT, one_mul, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, WT, one_mul]
  rw [E]
  calc
    _ ≤ ∑ i, w i x * (b*(1-1/geoSum (a/b) n)) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (WN i x)
      calc
        _ ≤ ∑ j, geoDate (a/b) j * feeGame a b j i := by
          apply sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (H i j x) (PN j)
        _ = _ := UP i
    _ = _ := by rw [← sum_mul, WT, one_mul]

/-- Integrate the trajectorywise inequality under any finite law. -/
theorem reward_variation_expected {X : Type*} [Fintype X]
    (n : ℕ) (a b : ℝ) (AN : 0 ≤ a) (BP : 0 < b)
    (p : X → ℝ) (PN : ∀ x, 0 ≤ p x) (PT : ∑ x, p x = 1)
    (v w : Fin (n+1) → X → ℝ) (H : DirectionalBounds a b v)
    (WN : ∀ i x, 0 ≤ w i x) (WT : ∀ x, ∑ i, w i x = 1) :
    (∑ x, p x * ∑ i, w i x*v i x) -
      (∑ j, geoDate (a/b) j * ∑ x, p x*v j x) ≤ b*(1-1/geoSum (a/b) n) := by
  have E : (∑ j, geoDate (a/b) j * ∑ x, p x*v j x) =
      ∑ x, p x * ∑ j, geoDate (a/b) j*v j x := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro j _
    ring
  rw [E, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ x, p x*(b*(1-1/geoSum (a/b) n)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (reward_variation_transfer n a b AN BP v w H WN WT x) (PN x)
    _ = _ := by rw [← sum_mul, PT, one_mul]

/-- Extremal profile for directional oscillations: a unique peak with
an earlier deficit a and a later deficit b. -/
def peakProfile (a b : ℝ) {n : ℕ} (j k : Fin (n+1)) : ℝ :=
  1 - feeGame a b j k

theorem peakProfile_range (a b : ℝ) (AN : 0 ≤ a) (AU : a ≤ 1)
    (BN : 0 ≤ b) (BU : b ≤ 1) {n : ℕ} (j k : Fin (n+1)) :
    0 ≤ peakProfile a b j k ∧ peakProfile a b j k ≤ 1 := by
  unfold peakProfile feeGame
  split_ifs <;> constructor <;> linarith

theorem peakProfile_directional (a b : ℝ) (AN : 0 ≤ a) (BN : 0 ≤ b) (n : ℕ) :
    DirectionalBounds a b (peakProfile a b : Fin (n+1) → Fin (n+1) → ℝ) := by
  intro i j k
  unfold peakProfile feeGame
  split_ifs <;> first | linarith | omega

theorem peakProfile_exact (a b : ℝ) (AN : 0 ≤ a) (BP : 0 < b) (n : ℕ)
    (j : Fin (n+1)) :
    ∑ k, geoDate (a/b) k.rev * peakProfile a b j k =
      1 - b*(1-1/geoSum (a/b) n) := by
  obtain ⟨_,_,_,QT,_,LO⟩ := geometric_date_saddle a b AN BP n
  simp_rw [peakProfile, mul_sub, mul_one, sum_sub_distrib]
  rw [QT, LO j]
  ring

#print axioms reward_variation_transfer
#print axioms reward_variation_expected
#print axioms peakProfile_range
#print axioms peakProfile_directional
#print axioms peakProfile_exact
end
end DecisionStoppingPathwiseTransfer
