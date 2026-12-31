import MathProofs.DecisionCapacityInvariant
import MathProofs.DecisionChannelCoverageGroup
namespace DecisionCapacity
open Finset
noncomputable section
variable {G Z : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

def hammingWeighted (ν : G→ℝ) (k x a : G) : ℝ :=
  ν (x-k)*(if a=k then 1 else 0)

theorem hammingWeighted_invariant (ν : G→ℝ) (k x a u:G) :
    hammingWeighted ν k x (a+u)=hammingWeighted ν (k-u) (x-u) a := by
  unfold hammingWeighted
  have E : x-u-(k-u)=x-k:=by abel
  rw [E]
  have T : a+u=k↔a=k-u := ⟨eq_sub_of_add_eq,add_eq_of_eq_sub⟩
  simp [T]

theorem bayes_hamming (ν : G→ℝ) (x a : G) :
    bayesTable (hammingWeighted ν) uniformPrior x a=ν (x-a)/(Fintype.card G:ℝ) := by
  classical
  unfold bayesTable hammingWeighted uniformPrior
  rw [sum_eq_single a]
  · simp [div_eq_mul_inv,mul_comm]
  · intro k _ hk;simp [Ne.symm hk]
  · simp

def peakSet (ν : G→ℝ) (r : ℝ) : Finset G := univ.filter (fun x=>ν x=r)

theorem mode_book_point (ν : G→ℝ) (r : ℝ) (V : ∀ y,ν y≤r)
    (d : Z→G) (x : G) :
    let a:ℝ:=(univ.image (fun z=>bayesTable (hammingWeighted ν) uniformPrior x (d z))).max' (by simp [univ_nonempty])
    a≤r/(Fintype.card G:ℝ) ∧
    (a=r/(Fintype.card G:ℝ) ↔ ∃ z:Z,ν (x-d z)=r) := by
  classical
  let b:= (univ.image (fun z=>bayesTable (hammingWeighted ν) uniformPrior x (d z))).max' (by simp [univ_nonempty])
  change b≤r/(Fintype.card G:ℝ) ∧ (b=r/(Fintype.card G:ℝ)↔_)
  have P : (0:ℝ)<Fintype.card G:=by exact_mod_cast Fintype.card_pos
  obtain ⟨z,_,hz⟩:=mem_image.mp (max'_mem (univ.image (fun z=>bayesTable (hammingWeighted ν) uniformPrior x (d z))) (by simp [univ_nonempty]))
  change bayesTable (hammingWeighted ν) uniformPrior x (d z)=b at hz
  rw [bayes_hamming] at hz
  have U : b≤r/(Fintype.card G:ℝ):=by rw [←hz];exact div_le_div_of_nonneg_right (V _) P.le
  refine ⟨U,?_⟩
  constructor
  · intro H
    refine ⟨z,?_⟩
    rw [H] at hz
    exact (div_left_inj' P.ne').mp hz
  · rintro ⟨j,hj⟩
    apply le_antisymm U
    have L:=book_score_dominates (hammingWeighted ν) uniformPrior d x j
    rw [bayes_hamming,hj] at L
    exact L

theorem mode_book_saturation (ν : G→ℝ) (r : ℝ) (V : ∀ y,ν y≤r) (d : Z→G) :
    bookValue (hammingWeighted ν) uniformPrior d≤r ∧
    (r≤bookValue (hammingWeighted ν) uniformPrior d ↔ ∀ x:G,∃ z:Z,ν (x-d z)=r) := by
  classical
  let b : G→ℝ := fun x=>(univ.image (fun z=>bayesTable (hammingWeighted ν) uniformPrior x (d z))).max' (by simp [univ_nonempty])
  have P : (0:ℝ)<Fintype.card G:=by exact_mod_cast Fintype.card_pos
  have U (x:G) : b x≤r/(Fintype.card G:ℝ):=(mode_book_point ν r V d x).1
  have C : (∑ x:G,r/(Fintype.card G:ℝ))=r := by rw [sum_const,card_univ,nsmul_eq_mul];field_simp
  change (∑ x,b x)≤r ∧ (r≤∑ x,b x↔_)
  have UB: (∑ x,b x)≤r := (sum_le_sum fun x _=>U x).trans_eq C
  refine ⟨UB,?_⟩
  constructor
  · intro H x
    have eq : b x=r/(Fintype.card G:ℝ) := by
      by_contra h
      have L : b x<r/(Fintype.card G:ℝ):=lt_of_le_of_ne (U x) h
      have T : (∑ x,b x)<∑ x:G,r/(Fintype.card G:ℝ):=sum_lt_sum (fun i _=>U i) ⟨x,mem_univ _,L⟩
      rw [C] at T
      exact (not_lt_of_ge H) T
    exact (mode_book_point ν r V d x).2.mp eq
  · intro H
    have J (x:G) : b x=r/(Fintype.card G:ℝ):=(mode_book_point ν r V d x).2.mpr (H x)
    simp_rw [J];rw [C]

theorem weighted_mode_capacity_saturation (ν : G→ℝ) (r : ℝ) (V : ∀ y,ν y≤r) :
    SharedPass (Z:=Z) (hammingWeighted ν) r ↔ ∃ d:Z→G,∀ x:G,∃ z:Z,ν (x-d z)=r := by
  rw [invariant_capacity_iff_uniform (hammingWeighted ν) (hammingWeighted_invariant ν) r]
  exact exists_congr fun d=>(mode_book_saturation ν r V d).2

theorem strict_mode_card (ν : G→ℝ) (r : ℝ) (s : G)
    (V : ∀ y,ν y≤r) (H : ∀ y,ν y=r↔y=s)
    (EX : SharedPass (Z:=Z) (hammingWeighted ν) r) :
    Fintype.card G≤Fintype.card Z := by
  obtain ⟨d,D⟩:=(weighted_mode_capacity_saturation ν r V).1 EX
  have SU : Function.Surjective d := by
    intro k
    obtain ⟨z,hz⟩:=D (k+s)
    have W := (H _).1 hz
    have T : k+s=s+d z := sub_eq_iff_eq_add.mp W
    rw [add_comm s (d z)] at T
    exact ⟨z,(add_right_cancel T).symm⟩
  exact Fintype.card_le_of_surjective d SU

#print axioms bayes_hamming
#print axioms mode_book_saturation
#print axioms weighted_mode_capacity_saturation
#print axioms strict_mode_card
end
end DecisionCapacity
