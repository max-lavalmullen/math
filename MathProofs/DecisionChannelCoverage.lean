import Mathlib
namespace DecisionChannelCoverage
open Finset
noncomputable section
variable {G Z : Type} [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- Unnormalized success mass of a noisy experiment with finite supports. -/
def successMass (Q : G→G→ℝ) (E : G→Z→ℝ) (D : Z→G→ℝ) (k : G) : ℝ :=
  ∑ x, Q k x * ∑ z,E x z*D z k

def bookCovers (S : G→G→Prop) [DecidableRel S] (d : Z→G) (x : G) : Prop := ∃ z,S (d z) x

def coverCount (S : G→G→Prop) [DecidableRel S] (d : Z→G) : ℕ := by
  classical
  exact (univ.filter (fun x=>bookCovers S d x)).card

theorem uniform_support_bound (S : G→G→Prop) [DecidableRel S]
    (E : G→Z→ℝ) (D : Z→G→ℝ)
    (EN : ∀ x z,0≤E x z) (ES : ∀ x,∑ z,E x z=1)
    (DN : ∀ z k,0≤D z k) (DS : ∀ z,∑ k,D z k=1)
    (c : ℕ) (C : ∀ d : Z→G,coverCount S d≤c) :
    (∑ k,successMass (fun k x=>if S k x then 1 else 0) E D k)≤c := by
  classical
  let A : Z→G→ℝ := fun z k=>∑ x,E x z*(if S k x then 1 else 0)
  have I (z : Z) : ∃ k : G, ∀ j,A z j≤A z k := by
    obtain ⟨k,_,K⟩:=exists_max_image univ (A z) univ_nonempty
    exact ⟨k,fun j=>K j (mem_univ _)⟩
  let d : Z→G := fun z=>Classical.choose (I z)
  have K (z : Z) (j : G) : A z j≤A z (d z) := Classical.choose_spec (I z) j
  have T : (∑ k,successMass (fun k x=>if S k x then 1 else 0) E D k)=
      ∑ z,∑ k,D z k*A z k := by
    unfold successMass A
    simp_rw [mul_sum]
    calc
      _ = ∑ k : G,∑ z : Z,∑ x : G,(if S k x then (1:ℝ) else 0)*(E x z*D z k) := by
        apply sum_congr rfl;intro k _;rw [sum_comm]
      _ = ∑ z : Z,∑ k : G,∑ x : G,(if S k x then (1:ℝ) else 0)*(E x z*D z k) := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl;intro z _
        apply sum_congr rfl;intro k _
        apply sum_congr rfl;intro x _;ring
  rw [T]
  have L : (∑ z,∑ k,D z k*A z k)≤∑ z,A z (d z) := by
    apply sum_le_sum;intro z _
    calc
      _ ≤ ∑ k,D z k*A z (d z) := sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (K z k) (DN z k)
      _ = _ := by rw [←sum_mul,DS,one_mul]
  refine L.trans ?_
  unfold A
  rw [sum_comm]
  have U (x : G) : (∑ z,E x z*(if S (d z) x then 1 else 0))≤ if bookCovers S d x then 1 else 0 := by
    by_cases h : bookCovers S d x
    · rw [if_pos h]
      calc
        _ ≤ ∑ z,E x z := by
          apply sum_le_sum;intro z _
          by_cases hz : S (d z) x
          · rw [if_pos hz,mul_one]
          · rw [if_neg hz,mul_zero];exact EN x z
        _ = _ := ES x
    · rw [if_neg h]
      have N (z : Z) : ¬ S (d z) x := fun hz=>h ⟨z,hz⟩
      simp [N]
  calc
    _ ≤ ∑ x : G,if bookCovers S d x then (1:ℝ) else 0 := sum_le_sum fun x _=>U x
    _ = (coverCount S d : ℝ) := by unfold coverCount;simp [←sum_filter]
    _ ≤ c := by exact_mod_cast C d

#print axioms uniform_support_bound
end
end DecisionChannelCoverage
