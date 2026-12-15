import MathProofs.ThreeWiseSharp.Ray35

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf35_15 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem sharpLeaf35_15_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] sharpLeaf35_15 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def sharpLeaf35_14 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem sharpLeaf35_14_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 32] ![16, 32, 32, 64] sharpLeaf35_14 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 32] ![16, 32, 32, 64] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def sharpLeaf35_13 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem sharpLeaf35_13_ok : tree19 sharpRay35 (-1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] sharpLeaf35_13 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def sharpSub35_0_3 : GridTree := .split 0 16 sharpLeaf35_14 sharpLeaf35_13
theorem sharpSub35_0_3_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] sharpSub35_0_3 := by
  change (![0, 0, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 32] (Function.update ![32, 32, 32, 64] (0 : I) 16) sharpLeaf35_14 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 32] (0 : I) 16) ![32, 32, 32, 64] sharpLeaf35_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (0 : I) 16 = ![16, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_14_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (0 : I) 16 = ![16, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_13_ok

def sharpSub35_0_4 : GridTree := .split 3 32 sharpLeaf35_15 sharpSub35_0_3
theorem sharpSub35_0_4_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 64] sharpSub35_0_4 := by
  change (![0, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) sharpLeaf35_15 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] sharpSub35_0_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_15_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_3_ok

def sharpLeaf35_12 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem sharpLeaf35_12_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 32, 0] ![16, 32, 64, 32] sharpLeaf35_12 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![0, 0, 32, 0] ![16, 32, 64, 32] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def sharpLeaf35_11 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem sharpLeaf35_11_ok : tree19 sharpRay35 (-1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] sharpLeaf35_11 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def sharpSub35_0_7 : GridTree := .split 0 16 sharpLeaf35_12 sharpLeaf35_11
theorem sharpSub35_0_7_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] sharpSub35_0_7 := by
  change (![0, 0, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 32] (0 : I) 16) sharpLeaf35_12 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 0, 32, 0] (0 : I) 16) ![32, 32, 64, 32] sharpLeaf35_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (0 : I) 16 = ![16, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_12_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (0 : I) 16 = ![16, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_11_ok

def sharpLeaf35_10 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem sharpLeaf35_10_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] sharpLeaf35_10 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def sharpSub35_0_9 : GridTree := .split 3 32 sharpSub35_0_7 sharpLeaf35_10
theorem sharpSub35_0_9_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 64] sharpSub35_0_9 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) sharpSub35_0_7 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] sharpLeaf35_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_7_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_10_ok

def sharpSub35_0_10 : GridTree := .split 2 32 sharpSub35_0_4 sharpSub35_0_9
theorem sharpSub35_0_10_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 32, 64, 64] sharpSub35_0_10 := by
  change (![0, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) sharpSub35_0_4 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] sharpSub35_0_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_4_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_9_ok

def sharpLeaf35_9 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem sharpLeaf35_9_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 0] ![16, 64, 32, 32] sharpLeaf35_9 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 0] ![16, 64, 32, 32] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def sharpLeaf35_8 : GridTree := .leaf none ![1, 2, 1, 1, 1, 1]
theorem sharpLeaf35_8_ok : tree19 sharpRay35 (-1 : ℤ) ![16, 32, 0, 0] ![32, 64, 32, 32] sharpLeaf35_8 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![16, 32, 0, 0] ![32, 64, 32, 32] none ![1, 2, 1, 1, 1, 1]
  decide +kernel

def sharpSub35_0_13 : GridTree := .split 0 16 sharpLeaf35_9 sharpLeaf35_8
theorem sharpSub35_0_13_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] sharpSub35_0_13 := by
  change (![0, 32, 0, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 32] (0 : I) 16) sharpLeaf35_9 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 32, 0, 0] (0 : I) 16) ![32, 64, 32, 32] sharpLeaf35_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 32] : IV) (0 : I) 16 = ![16, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_9_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (0 : I) 16 = ![16, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_8_ok

def sharpLeaf35_7 : GridTree := .leaf none ![1, 2, 1, 1, 1, 1]
theorem sharpLeaf35_7_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] sharpLeaf35_7 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] none ![1, 2, 1, 1, 1, 1]
  decide +kernel

def sharpSub35_0_15 : GridTree := .split 3 32 sharpSub35_0_13 sharpLeaf35_7
theorem sharpSub35_0_15_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 64] sharpSub35_0_15 := by
  change (![0, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) sharpSub35_0_13 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] sharpLeaf35_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_13_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_7_ok

def sharpLeaf35_6 : GridTree := .leaf none ![1, 2, 1, 1, 1, 1]
theorem sharpLeaf35_6_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] sharpLeaf35_6 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] none ![1, 2, 1, 1, 1, 1]
  decide +kernel

def sharpSub35_0_17 : GridTree := .split 2 32 sharpSub35_0_15 sharpLeaf35_6
theorem sharpSub35_0_17_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 0] ![32, 64, 64, 64] sharpSub35_0_17 := by
  change (![0, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) sharpSub35_0_15 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] sharpLeaf35_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_15_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_6_ok

def sharpSub35_0_18 : GridTree := .split 1 32 sharpSub35_0_10 sharpSub35_0_17
theorem sharpSub35_0_18_ok : tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] sharpSub35_0_18 := by
  change (![0, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) sharpSub35_0_10 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] sharpSub35_0_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_10_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_0_17_ok

end MathProofs.ConcaveCoverage.Box
