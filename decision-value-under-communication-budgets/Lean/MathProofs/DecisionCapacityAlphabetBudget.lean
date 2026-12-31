import MathProofs.DecisionCapacityBudget
namespace DecisionCapacity
open Finset
noncomputable section
variable {K X A : Type} [Fintype K] [Fintype X] [Fintype A]
  [DecidableEq K] [DecidableEq X] [DecidableEq A] [Nonempty K] [Nonempty A]

/-- The seed selects an actual finite encoder and decoder of a publicly
known alphabet size, from 1 through N. Cost is cardinality, not bit length. -/
abbrev AlphabetPlan (X A : Type) (N : ℕ) :=
  Σ m : Fin N, (X→Fin (m.val+1))×(Fin (m.val+1)→A)

def alphabetCost {N : ℕ} (p:AlphabetPlan X A N) : ℝ := (p.1.val:ℝ)+1

def alphabetReward {N : ℕ} (W : K→X→A→ℝ) (k : K) (p:AlphabetPlan X A N) : ℝ :=
  purePayoff W p.2.1 p.2.2 k

def AlphabetPass (N:ℕ) (W:K→X→A→ℝ) (B R:ℝ) [Nonempty (Fin N)] : Prop :=
  ∃ π:AlphabetPlan X A N→ℝ,PriorOK π ∧
    (∑ p,π p*alphabetCost p)≤B ∧ ∀ k,R≤∑ p,π p*alphabetReward W k p

theorem alphabet_plan_score_le_book {N : ℕ} (W : K→X→A→ℝ) (q : K→ℝ) (p:AlphabetPlan X A N) :
    menuScore (alphabetReward W) q p≤bookValue W q p.2.2 := by
  classical
  unfold menuScore alphabetReward purePayoff bookValue
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun x _=>book_score_dominates W q p.2.2 x (p.2.1 x)

theorem alphabet_plan_score_attained {N : ℕ} (W : K→X→A→ℝ) (q : K→ℝ)
    (m:Fin N) (d:Fin (m.val+1)→A) :
    ∃ p:AlphabetPlan X A N, p.1=m ∧ menuScore (alphabetReward W) q p=bookValue W q d := by
  obtain ⟨e,H⟩:=book_attained W q d
  exact ⟨⟨m,(e,d)⟩,rfl,H⟩

theorem expected_alphabet_price (N:ℕ) [Nonempty (Fin N)] (W:K→X→A→ℝ) (B R:ℝ) :
    AlphabetPass N W B R ↔ 1≤B ∧
      (∀ q:K→ℝ,PriorOK q→∀ l:ℝ,0≤l→∃ (m:Fin N) (d:Fin (m.val+1)→A),
        R-l*B≤bookValue W q d-l*((m.val:ℝ)+1)) := by
  classical
  have NP : 0<N:=Nat.pos_of_ne_zero (by intro h;subst N;obtain ⟨i⟩:=inferInstanceAs (Nonempty (Fin 0));exact Fin.elim0 i)
  letI : Nonempty (AlphabetPlan X A N):=⟨⟨⟨0,NP⟩,(fun _=>0,fun _=>Classical.choice inferInstance)⟩⟩
  unfold AlphabetPass
  rw [resource_price_dual]
  constructor
  · rintro ⟨⟨p,hp⟩,H⟩
    refine ⟨?_,fun q hq l L=>?_⟩
    · exact (by unfold alphabetCost;linarith [Nat.cast_nonneg (α:=ℝ) p.1.val] : 1≤alphabetCost p).trans hp
    · obtain ⟨j,hj⟩:=H q hq l L
      exact ⟨j.1,j.2.2,hj.trans (sub_le_sub_right (alphabet_plan_score_le_book W q j) _)⟩
  · rintro ⟨B1,H⟩
    let p : AlphabetPlan X A N:=⟨⟨0,NP⟩,(fun _=>0,fun _=>Classical.choice inferInstance)⟩
    refine ⟨⟨p,?_⟩,fun q hq l L=>?_⟩
    · simpa [p,alphabetCost] using B1
    · obtain ⟨m,d,hd⟩:=H q hq l L
      obtain ⟨p,hp,hv⟩:=alphabet_plan_score_attained W q m d
      exact ⟨p,by rw [hv];simpa [alphabetCost,hp] using hd⟩

#print axioms expected_alphabet_price
end
end DecisionCapacity
