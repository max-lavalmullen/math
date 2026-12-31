import MathProofs.DecisionCapacityWeightedPeak
import MathProofs.DecisionChannelCoverageExact
namespace DecisionCapacity
open Finset DecisionChannelCoverage
noncomputable section
variable {G Z : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

local instance (S : Finset G) (d : Z→G) (x:G) : Decidable (bookCovers (groupSupport S) d x) := inferInstanceAs (Decidable (∃ z:Z,x-d z∈S))

def levelNoise (S : Finset G) (t δ : ℝ) (x : G) := t+δ*(if x∈S then 1 else 0)

theorem levelNoise_total (S : Finset G) (t δ : ℝ) :
    ∑ x,levelNoise S t δ x=(Fintype.card G:ℝ)*t+δ*S.card := by
  unfold levelNoise
  simp_rw [sum_add_distrib,←mul_sum]
  simp

theorem levelNoise_book_point (S : Finset G) (t δ : ℝ) (H : 0≤δ) (d : Z→G) (x : G) :
    let v:ℝ:=(univ.image (fun z=>bayesTable (hammingWeighted (levelNoise S t δ)) uniformPrior x (d z))).max' (by simp [univ_nonempty])
    v=(t+δ*(if bookCovers (groupSupport S) d x then 1 else 0))/(Fintype.card G:ℝ) := by
  classical
  let b:= (univ.image (fun z=>bayesTable (hammingWeighted (levelNoise S t δ)) uniformPrior x (d z))).max' (by simp [univ_nonempty])
  change b=_
  have P : (0:ℝ)<Fintype.card G:=by exact_mod_cast Fintype.card_pos
  obtain ⟨z,_,hz⟩:=mem_image.mp (max'_mem (univ.image (fun z=>bayesTable (hammingWeighted (levelNoise S t δ)) uniformPrior x (d z))) (by simp [univ_nonempty]))
  change bayesTable (hammingWeighted (levelNoise S t δ)) uniformPrior x (d z)=b at hz
  rw [bayes_hamming] at hz
  by_cases h : bookCovers (groupSupport S) d x
  · rw [if_pos h,mul_one]
    have U : b≤(t+δ)/(Fintype.card G:ℝ) := by
      rw [←hz];apply div_le_div_of_nonneg_right _ P.le
      unfold levelNoise;split <;> linarith
    obtain ⟨j,hj⟩:=h
    have T:=book_score_dominates (hammingWeighted (levelNoise S t δ)) uniformPrior d x j
    rw [bayes_hamming] at T
    change x-d j∈S at hj
    simp [levelNoise,hj] at T
    exact le_antisymm U T
  · have N : ¬x-d z∈S:=fun hz=>h ⟨z,hz⟩
    rw [←hz,if_neg h,levelNoise,if_neg N]

theorem levelNoise_book (S : Finset G) (t δ : ℝ) (H : 0≤δ) (d : Z→G) :
    bookValue (hammingWeighted (levelNoise S t δ)) uniformPrior d=
      t+δ*(coverCount (groupSupport S) d:ℝ)/(Fintype.card G:ℝ) := by
  classical
  unfold bookValue
  simp_rw [levelNoise_book_point S t δ H d]
  rw [←sum_div,sum_add_distrib]
  rw [←mul_sum]
  have J : (∑ x : G,if bookCovers (groupSupport S) d x then (1:ℝ) else 0)=coverCount (groupSupport S) d:=by
    unfold coverCount
    simp
    congr 1
    ext x
    simp
  rw [J,sum_const,card_univ,nsmul_eq_mul]
  have P : (0:ℝ)<Fintype.card G:=by exact_mod_cast Fintype.card_pos
  field_simp
  ring

theorem levelNoise_capacity_exact (S : Finset G) (t δ : ℝ) (H : 0≤δ)
    (c : ℕ) (C : ∀ d:Z→G,coverCount (groupSupport S) d≤c)
    (d : Z→G) (D : coverCount (groupSupport S) d=c) :
    SharedPass (Z:=Z) (hammingWeighted (levelNoise S t δ)) (t+δ*c/(Fintype.card G:ℝ)) ∧
    ∀ v,SharedPass (Z:=Z) (hammingWeighted (levelNoise S t δ)) v→v≤t+δ*c/(Fintype.card G:ℝ) := by
  have W := invariant_capacity_iff_uniform (Z:=Z) (hammingWeighted (levelNoise S t δ)) (hammingWeighted_invariant _) 
  refine ⟨(W _).2 ⟨d,?_⟩,fun v EX=>?_⟩
  · rw [levelNoise_book S t δ H d,D]
  · obtain ⟨b,hb⟩:=(W v).1 EX
    rw [levelNoise_book S t δ H b] at hb
    apply hb.trans
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast C b) H

#print axioms levelNoise_total
#print axioms levelNoise_book
#print axioms levelNoise_capacity_exact
end
end DecisionCapacity
