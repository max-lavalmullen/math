import Mathlib.Tactic
namespace DecisionStoppingObedienceCliff
noncomputable section
open Finset

/-- Independent fair bits. Actions 1 and 2 predict the first bit; 3--6
predict both bits, and action 0 is an outside option. Receiver payoff
is expressed in tenths. -/
def recv (s : Fin 2 × Fin 2) (a : Fin 7) : ℝ :=
  if a.val = 0 then 8
  else if a.val ≤ 2 then (if a.val = s.1.val + 1 then 9 else 0)
  else if a.val = 3 + 2*s.1.val + s.2.val then 10 else 0

def sender (a : Fin 7) : ℝ := if a.val = 1 ∨ a.val = 2 then 1 else 0

def before (a : Fin 7) : ℝ :=
  (recv (0,0) a + recv (0,1) a + recv (1,0) a + recv (1,1) a)/4

def middle (x : Fin 2) (a : Fin 7) : ℝ := (recv (x,0) a + recv (x,1) a)/2

def middleBest (x : Fin 2) : Fin 7 := ⟨x.val+1, by omega⟩
def afterBest (s : Fin 2 × Fin 2) : Fin 7 := ⟨3+2*s.1.val+s.2.val, by omega⟩

theorem unique_before (a : Fin 7) (h : a ≠ 0) : before a < before 0 := by
  fin_cases a <;> norm_num [before, recv] at *

theorem unique_middle (x : Fin 2) (a : Fin 7) (h : a ≠ middleBest x) :
    middle x a < middle x (middleBest x) := by
  fin_cases x <;> fin_cases a <;> norm_num [middle,middleBest,recv] at *

theorem unique_after (s : Fin 2 × Fin 2) (a : Fin 7) (h : a ≠ afterBest s) :
    recv s a < recv s (afterBest s) := by
  obtain ⟨x,y⟩ := s
  fin_cases x <;> fin_cases y <;> fin_cases a <;> norm_num [afterBest,recv] at *

theorem sender_cliff (x y : Fin 2) :
    sender 0 = 0 ∧ sender (middleBest x) = 1 ∧ sender (afterBest (x,y)) = 0 := by
  fin_cases x <;> fin_cases y <;> norm_num [sender,middleBest,afterBest]

theorem sender_has_universal_oracle :
    (∀ a, 0 ≤ sender a ∧ sender a ≤ 1) ∧ ∀ a, sender a ≤ sender 1 := by
  constructor
  · intro a; fin_cases a <;> norm_num [sender]
  · intro a; fin_cases a <;> norm_num [sender]

#print axioms unique_before
#print axioms unique_middle
#print axioms unique_after
#print axioms sender_cliff
#print axioms sender_has_universal_oracle
end
end DecisionStoppingObedienceCliff
