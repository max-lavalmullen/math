import MathProofs.DecisionCapacityTwoLevel
import MathProofs.DecisionChannelCoverageCyclic
namespace DecisionCapacity
open Finset DecisionChannelCoverage
noncomputable section

def cycNoise (δ : ℝ) : ZMod 12→ℝ := levelNoise cyclicNoise ((1-3*δ)/12) δ

def cycW (δ : ℝ) : ZMod 12→ZMod 12→ZMod 12→ℝ := hammingWeighted (cycNoise δ)

def cycValue (δ : ℝ) (c : ℕ) : ℝ := (1-3*δ)/12+δ*c/12

def ExactPass {K X A Z : Type} [Fintype K] [Fintype X] [Fintype A] [Fintype Z]
    (W : K→X→A→ℝ) (v : ℝ) : Prop :=
  SharedPass (Z:=Z) W v ∧ ∀ w,SharedPass (Z:=Z) W w→w≤v

theorem cyc_positive_normalization (δ : ℝ) (D : 0 < δ) (DU : δ < 1/3) :
    (∀ x,0 < cycNoise δ x) ∧ (∑ x,cycNoise δ x=1) ∧
    (∀ x,|cycNoise δ x-1/12|≤3*δ/4) := by
  constructor
  · intro x;unfold cycNoise levelNoise;split <;> linarith
  · constructor
    · unfold cycNoise
      rw [levelNoise_total,ZMod.card,cyclic_noise_card]
      norm_num;ring
    · intro x;unfold cycNoise levelNoise;split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem cyc_level_exact_of_cover {m c:ℕ} (δ : ℝ) (D : 0≤δ)
    (C : ∀ d:Fin (m+1)→ZMod 12,coverCount (groupSupport cyclicNoise) d≤c)
    (d:Fin (m+1)→ZMod 12) (H : coverCount (groupSupport cyclicNoise) d=c) :
    ExactPass (Z:=Fin (m+1)) (cycW δ) (cycValue δ c) := by
  unfold ExactPass cycW cycNoise cycValue
  simpa only [ZMod.card,Nat.cast_ofNat] using levelNoise_capacity_exact cyclicNoise ((1-3*δ)/12) δ D c C d H

theorem cyc_level_three (δ : ℝ) (D : 0≤δ) : ExactPass (Z:=Fin 3) (cycW δ) (cycValue δ 9) := by
  let d : Fin 3→ZMod 12 := ![0,4,8]
  have C (d' : Fin 3→ZMod 12) : coverCount (groupSupport cyclicNoise) d'≤9 := by
    rw [cyclic_count_image]
    exact (cyclic_union_le _).trans (by have H:=card_image_le (s:=univ) (f:=d');simp at H;omega)
  have H : coverCount (groupSupport cyclicNoise) d=9 := by rw [cyclic_count_image];decide
  exact cyc_level_exact_of_cover δ D C d H

theorem cyc_level_four (δ : ℝ) (D : 0≤δ) : ExactPass (Z:=Fin 4) (cycW δ) (cycValue δ 10) := by
  let d : Fin 4→ZMod 12 := ![5,6,10,11]
  have C (d' : Fin 4→ZMod 12) : coverCount (groupSupport cyclicNoise) d'≤10 := by
    rw [cyclic_count_image]
    apply cyclic_four_upper
    have H:=card_image_le (s:=univ) (f:=d')
    simpa using H
  have H : coverCount (groupSupport cyclicNoise) d=10 := by rw [cyclic_count_image];decide
  exact cyc_level_exact_of_cover δ D C d H

theorem cyc_level_five (δ : ℝ) (D : 0≤δ) : ExactPass (Z:=Fin 5) (cycW δ) (cycValue δ 12) := by
  let d : Fin 5→ZMod 12 := ![3,5,6,10,11]
  have C (d' : Fin 5→ZMod 12) : coverCount (groupSupport cyclicNoise) d'≤12 := by
    rw [cyclic_count_image]
    exact (card_le_univ _).trans (by rw [ZMod.card])
  have H : coverCount (groupSupport cyclicNoise) d=12 := by rw [cyclic_count_image];decide
  exact cyc_level_exact_of_cover δ D C d H

/-- Nonconcavity of alphabet capacity persists at arbitrary proximity to the
uninformative channel while all transition probabilities are strictly positive. -/
theorem positive_channel_nonconcavity (η : ℝ) (H : 0 < η) :
    ∃ δ:ℝ,0 < δ ∧ δ < 1/3 ∧
    (∀ x,0 < cycNoise δ x) ∧ (∑ x,cycNoise δ x=1) ∧
    (∀ x,|cycNoise δ x-1/12| < η) ∧
    ExactPass (Z:=Fin 3) (cycW δ) (cycValue δ 9) ∧
    ExactPass (Z:=Fin 4) (cycW δ) (cycValue δ 10) ∧
    ExactPass (Z:=Fin 5) (cycW δ) (cycValue δ 12) ∧
    (cycValue δ 9+cycValue δ 12)/2-cycValue δ 10=δ/24:=by
  let δ:=min η (1/6:ℝ)
  have DP : 0 < δ:=lt_min H (by norm_num)
  have DD : δ < 1/3:=(min_le_right η (1/6:ℝ)).trans_lt (by norm_num)
  obtain ⟨N,S,U⟩:=cyc_positive_normalization δ DP DD
  refine ⟨δ,DP,DD,N,S,?_,cyc_level_three δ DP.le,cyc_level_four δ DP.le,cyc_level_five δ DP.le,?_⟩
  · intro x;apply (U x).trans_lt
    have E : δ≤η:=min_le_left η (1/6:ℝ)
    linarith
  · unfold cycValue;push_cast;ring

#print axioms cyc_positive_normalization
#print axioms cyc_level_three
#print axioms cyc_level_four
#print axioms cyc_level_five
#print axioms positive_channel_nonconcavity
end
end DecisionCapacity
