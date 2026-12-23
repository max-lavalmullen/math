import MathProofs.ThreeWiseFour.Orbit26Chunk00
import MathProofs.ThreeWiseFour.Orbit26Chunk01
import MathProofs.ThreeWiseFour.Orbit26Chunk02
import MathProofs.ThreeWiseFour.Orbit26Chunk03
import MathProofs.ThreeWiseFour.Orbit26Chunk04
import MathProofs.ThreeWiseFour.Orbit26Chunk05
import MathProofs.ThreeWiseFour.Orbit26Chunk06
import MathProofs.ThreeWiseFour.Orbit26Chunk07
import MathProofs.ThreeWiseFour.Orbit26Chunk08
import MathProofs.ThreeWiseFour.Orbit26Chunk09
import MathProofs.ThreeWiseFour.Orbit26Chunk10
import MathProofs.ThreeWiseFour.Orbit26Chunk11
import MathProofs.ThreeWiseFour.Orbit26Chunk12
import MathProofs.ThreeWiseFour.Orbit26Chunk13
import MathProofs.ThreeWiseFour.Orbit26Chunk14
import MathProofs.ThreeWiseFour.Orbit26Chunk15

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def join26_0 : GridTree := .split 1 16 tree26_1 tree26_2
theorem join26_valid_0 : treeValid ray26 ![16, 0, 0, 0] ![32, 32, 32, 32] join26_0 := by
  change ![16, 0, 0, 0] (1 : I) ≤ 16 ∧ 16 ≤ ![32, 32, 32, 32] (1 : I) ∧
    treeValid ray26 ![16, 0, 0, 0] (Function.update ![32, 32, 32, 32] (1 : I) 16) tree26_1 ∧
    treeValid ray26 (Function.update ![16, 0, 0, 0] (1 : I) 16) ![32, 32, 32, 32] tree26_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![32, 32, 32, 32] : IV) (1 : I) 16 = ![32, 16, 32, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_1
  · have h : Function.update (![16, 0, 0, 0] : IV) (1 : I) 16 = ![16, 16, 0, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_2

def join26_1 : GridTree := .split 0 16 tree26_0 join26_0
theorem join26_valid_1 : treeValid ray26 ![0, 0, 0, 0] ![32, 32, 32, 32] join26_1 := by
  change ![0, 0, 0, 0] (0 : I) ≤ 16 ∧ 16 ≤ ![32, 32, 32, 32] (0 : I) ∧
    treeValid ray26 ![0, 0, 0, 0] (Function.update ![32, 32, 32, 32] (0 : I) 16) tree26_0 ∧
    treeValid ray26 (Function.update ![0, 0, 0, 0] (0 : I) 16) ![32, 32, 32, 32] join26_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![32, 32, 32, 32] : IV) (0 : I) 16 = ![16, 32, 32, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_0
  · have h : Function.update (![0, 0, 0, 0] : IV) (0 : I) 16 = ![16, 0, 0, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_0

def join26_2 : GridTree := .split 3 32 join26_1 tree26_3
theorem join26_valid_2 : treeValid ray26 ![0, 0, 0, 0] ![32, 32, 32, 64] join26_2 := by
  change ![0, 0, 0, 0] (3 : I) ≤ 32 ∧ 32 ≤ ![32, 32, 32, 64] (3 : I) ∧
    treeValid ray26 ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) join26_1 ∧
    treeValid ray26 (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] tree26_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_1
  · have h : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_3

def join26_3 : GridTree := .split 3 32 tree26_4 tree26_5
theorem join26_valid_3 : treeValid ray26 ![0, 0, 32, 0] ![32, 32, 64, 64] join26_3 := by
  change ![0, 0, 32, 0] (3 : I) ≤ 32 ∧ 32 ≤ ![32, 32, 64, 64] (3 : I) ∧
    treeValid ray26 ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) tree26_4 ∧
    treeValid ray26 (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] tree26_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_4
  · have h : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_5

def join26_4 : GridTree := .split 2 32 join26_2 join26_3
theorem join26_valid_4 : treeValid ray26 ![0, 0, 0, 0] ![32, 32, 64, 64] join26_4 := by
  change ![0, 0, 0, 0] (2 : I) ≤ 32 ∧ 32 ≤ ![32, 32, 64, 64] (2 : I) ∧
    treeValid ray26 ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) join26_2 ∧
    treeValid ray26 (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] join26_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_2
  · have h : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_3

def join26_5 : GridTree := .split 3 32 tree26_6 tree26_7
theorem join26_valid_5 : treeValid ray26 ![0, 32, 0, 0] ![32, 64, 32, 64] join26_5 := by
  change ![0, 32, 0, 0] (3 : I) ≤ 32 ∧ 32 ≤ ![32, 64, 32, 64] (3 : I) ∧
    treeValid ray26 ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) tree26_6 ∧
    treeValid ray26 (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] tree26_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_6
  · have h : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_7

def join26_6 : GridTree := .split 2 32 join26_5 tree26_8
theorem join26_valid_6 : treeValid ray26 ![0, 32, 0, 0] ![32, 64, 64, 64] join26_6 := by
  change ![0, 32, 0, 0] (2 : I) ≤ 32 ∧ 32 ≤ ![32, 64, 64, 64] (2 : I) ∧
    treeValid ray26 ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) join26_5 ∧
    treeValid ray26 (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] tree26_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_5
  · have h : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_8

def join26_7 : GridTree := .split 1 32 join26_4 join26_6
theorem join26_valid_7 : treeValid ray26 ![0, 0, 0, 0] ![32, 64, 64, 64] join26_7 := by
  change ![0, 0, 0, 0] (1 : I) ≤ 32 ∧ 32 ≤ ![32, 64, 64, 64] (1 : I) ∧
    treeValid ray26 ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) join26_4 ∧
    treeValid ray26 (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] join26_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_4
  · have h : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_6

def join26_8 : GridTree := .split 2 16 tree26_10 tree26_11
theorem join26_valid_8 : treeValid ray26 ![32, 16, 0, 0] ![48, 32, 32, 32] join26_8 := by
  change ![32, 16, 0, 0] (2 : I) ≤ 16 ∧ 16 ≤ ![48, 32, 32, 32] (2 : I) ∧
    treeValid ray26 ![32, 16, 0, 0] (Function.update ![48, 32, 32, 32] (2 : I) 16) tree26_10 ∧
    treeValid ray26 (Function.update ![32, 16, 0, 0] (2 : I) 16) ![48, 32, 32, 32] tree26_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![48, 32, 32, 32] : IV) (2 : I) 16 = ![48, 32, 16, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_10
  · have h : Function.update (![32, 16, 0, 0] : IV) (2 : I) 16 = ![32, 16, 16, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_11

def join26_9 : GridTree := .split 1 16 tree26_9 join26_8
theorem join26_valid_9 : treeValid ray26 ![32, 0, 0, 0] ![48, 32, 32, 32] join26_9 := by
  change ![32, 0, 0, 0] (1 : I) ≤ 16 ∧ 16 ≤ ![48, 32, 32, 32] (1 : I) ∧
    treeValid ray26 ![32, 0, 0, 0] (Function.update ![48, 32, 32, 32] (1 : I) 16) tree26_9 ∧
    treeValid ray26 (Function.update ![32, 0, 0, 0] (1 : I) 16) ![48, 32, 32, 32] join26_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![48, 32, 32, 32] : IV) (1 : I) 16 = ![48, 16, 32, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_9
  · have h : Function.update (![32, 0, 0, 0] : IV) (1 : I) 16 = ![32, 16, 0, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_8

def join26_10 : GridTree := .split 0 48 join26_9 tree26_12
theorem join26_valid_10 : treeValid ray26 ![32, 0, 0, 0] ![64, 32, 32, 32] join26_10 := by
  change ![32, 0, 0, 0] (0 : I) ≤ 48 ∧ 48 ≤ ![64, 32, 32, 32] (0 : I) ∧
    treeValid ray26 ![32, 0, 0, 0] (Function.update ![64, 32, 32, 32] (0 : I) 48) join26_9 ∧
    treeValid ray26 (Function.update ![32, 0, 0, 0] (0 : I) 48) ![64, 32, 32, 32] tree26_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![64, 32, 32, 32] : IV) (0 : I) 48 = ![48, 32, 32, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_9
  · have h : Function.update (![32, 0, 0, 0] : IV) (0 : I) 48 = ![48, 0, 0, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_12

def join26_11 : GridTree := .split 3 32 join26_10 tree26_13
theorem join26_valid_11 : treeValid ray26 ![32, 0, 0, 0] ![64, 32, 32, 64] join26_11 := by
  change ![32, 0, 0, 0] (3 : I) ≤ 32 ∧ 32 ≤ ![64, 32, 32, 64] (3 : I) ∧
    treeValid ray26 ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) join26_10 ∧
    treeValid ray26 (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] tree26_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_10
  · have h : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_13

def join26_12 : GridTree := .split 2 32 join26_11 tree26_14
theorem join26_valid_12 : treeValid ray26 ![32, 0, 0, 0] ![64, 32, 64, 64] join26_12 := by
  change ![32, 0, 0, 0] (2 : I) ≤ 32 ∧ 32 ≤ ![64, 32, 64, 64] (2 : I) ∧
    treeValid ray26 ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) join26_11 ∧
    treeValid ray26 (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] tree26_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_11
  · have h : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_14

def join26_13 : GridTree := .split 1 32 join26_12 tree26_15
theorem join26_valid_13 : treeValid ray26 ![32, 0, 0, 0] ![64, 64, 64, 64] join26_13 := by
  change ![32, 0, 0, 0] (1 : I) ≤ 32 ∧ 32 ≤ ![64, 64, 64, 64] (1 : I) ∧
    treeValid ray26 ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) join26_12 ∧
    treeValid ray26 (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] tree26_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_12
  · have h : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact valid26_15

def join26_14 : GridTree := .split 0 32 join26_7 join26_13
theorem join26_valid_14 : treeValid ray26 ![0, 0, 0, 0] ![64, 64, 64, 64] join26_14 := by
  change ![0, 0, 0, 0] (0 : I) ≤ 32 ∧ 32 ≤ ![64, 64, 64, 64] (0 : I) ∧
    treeValid ray26 ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) join26_7 ∧
    treeValid ray26 (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] join26_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_7
  · have h : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact join26_valid_13
def tree26 : GridTree := join26_14
theorem tree26_valid : treeValid ray26 (fun _ => 0) (fun _ => 64) tree26 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by
    funext i
    fin_cases i <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by
    funext i
    fin_cases i <;> decide +kernel
  rw [← h0,← h1]
  exact join26_valid_14
#print axioms tree26_valid
end MathProofs.ConcaveCoverage.Box
