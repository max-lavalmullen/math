import Mathlib.Tactic
namespace NoisyWheel
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 0

-- A deterministic encoder assignment has four possible fingerprints.
def prob (b:Fin 2) (c:Fin 4):ℕ :=
  if c=0 then 0 else if c=3 then 10 else if b=0 then (if c=1 then 9 else 1)
  else (if c=1 then 4 else 6)

def left (i:Fin 10):Fin 6 := ⟨i.val%5,by omega⟩
def right (i:Fin 10):Fin 6 := if i.val<5 then ⟨(i.val+1)%5,by omega⟩ else 5

-- Decoder actions: always left, always right, symbol zero selects left,
-- symbol one selects left. The first component chooses a feedback row.
def pairOutcome (x y:Fin 4) (b:Fin 2) (d:Fin 4):ℕ×ℕ :=
  if d=0 then (10,0) else if d=1 then (0,10)
  else if d=2 then (10-prob b x,prob b y) else (prob b x,10-prob b y)

def wL (i:Fin 10):ℕ := if i.val<5 then 11 else 22
def wR (i:Fin 10):ℕ := if i.val<5 then 11 else 20
def weightedOutcome (w z:ℕ) (x y:Fin 4) (b:Fin 2) (d:Fin 4):ℕ :=
  w*(pairOutcome x y b d).1+z*(pairOutcome x y b d).2

def branchPeak (w z:ℕ) (x y:Fin 4) (b:Fin 2):ℕ :=
  max (max (weightedOutcome w z x y b 0) (weightedOutcome w z x y b 1))
      (max (weightedOutcome w z x y b 2) (weightedOutcome w z x y b 3))

def peak (w z:ℕ) (x y:Fin 4):ℕ:=max (branchPeak w z x y 0) (branchPeak w z x y 1)
theorem peak_bounds (w z:ℕ) (x y:Fin 4) (b:Fin 2) (d:Fin 4):
    weightedOutcome w z x y b d≤peak w z x y := by
  fin_cases b <;> fin_cases d <;>
    first
    | exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    | exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    | exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    | exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    | exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    | exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
    | exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    | exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

def score (e:Fin 6→Fin 4):ℕ := ∑ i:Fin 10,peak (wL i) (wR i) (e (left i)) (e (right i))
def balancedScore (e:Fin 6→Fin 4):ℕ :=
  ∑ i:Fin 10,(if i.val<5 then 3 else 4)*peak 1 1 (e (left i)) (e (right i))

def encoder (a b c d e f:Fin 4) (i:Fin 6):Fin 4 := if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else if i=4 then e else f


#print axioms peak_bounds
end NoisyWheel
