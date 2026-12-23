import MathProofs.ThreeWiseSharp.Ray28

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf28_7 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf28_7_ok : tree19 sharpRay28 (1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] sharpLeaf28_7 := by
  change leaf19 sharpRay28 (1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf28_6 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf28_6_ok : tree19 sharpRay28 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] sharpLeaf28_6 := by
  change leaf19 sharpRay28 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf28_5 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf28_5_ok : tree19 sharpRay28 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] sharpLeaf28_5 := by
  change leaf19 sharpRay28 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf28_4 : GridTree := .leaf (some (5 : M)) ![2, 1, 1, 0, 0, 1]
theorem sharpLeaf28_4_ok : tree19 sharpRay28 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] sharpLeaf28_4 := by
  change leaf19 sharpRay28 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] (some (5 : M)) ![2, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub28_0_4 : GridTree := .split 3 32 sharpLeaf28_5 sharpLeaf28_4
theorem sharpSub28_0_4_ok : tree19 sharpRay28 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] sharpSub28_0_4 := by
  change (![32, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay28 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 64] (3 : I) 32) sharpLeaf28_5 ∧
    tree19 sharpRay28 (1 : ℤ) (Function.update ![32, 0, 32, 0] (3 : I) 32) ![64, 32, 64, 64] sharpLeaf28_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (3 : I) 32 = ![64, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf28_5_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (3 : I) 32 = ![32, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf28_4_ok

def sharpSub28_0_5 : GridTree := .split 2 32 sharpLeaf28_6 sharpSub28_0_4
theorem sharpSub28_0_5_ok : tree19 sharpRay28 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] sharpSub28_0_5 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay28 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) sharpLeaf28_6 ∧
    tree19 sharpRay28 (1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] sharpSub28_0_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf28_6_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub28_0_4_ok

def sharpLeaf28_3 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf28_3_ok : tree19 sharpRay28 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] sharpLeaf28_3 := by
  change leaf19 sharpRay28 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf28_2 : GridTree := .leaf (some (3 : M)) ![2, 1, 0, 1, 0, 1]
theorem sharpLeaf28_2_ok : tree19 sharpRay28 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] sharpLeaf28_2 := by
  change leaf19 sharpRay28 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] (some (3 : M)) ![2, 1, 0, 1, 0, 1]
  decide +kernel

def sharpSub28_0_8 : GridTree := .split 3 32 sharpLeaf28_3 sharpLeaf28_2
theorem sharpSub28_0_8_ok : tree19 sharpRay28 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] sharpSub28_0_8 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay28 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 64] (3 : I) 32) sharpLeaf28_3 ∧
    tree19 sharpRay28 (1 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 32) ![64, 64, 32, 64] sharpLeaf28_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (3 : I) 32 = ![64, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf28_3_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 32 = ![32, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf28_2_ok

def sharpLeaf28_1 : GridTree := .leaf (some (3 : M)) ![2, 1, 0, 0, 1, 1]
theorem sharpLeaf28_1_ok : tree19 sharpRay28 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 32] sharpLeaf28_1 := by
  change leaf19 sharpRay28 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 32] (some (3 : M)) ![2, 1, 0, 0, 1, 1]
  decide +kernel

def sharpLeaf28_0 : GridTree := .leaf (some (0 : M)) ![2, 1, 0, 0, 1, 1]
theorem sharpLeaf28_0_ok : tree19 sharpRay28 (1 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] sharpLeaf28_0 := by
  change leaf19 sharpRay28 (1 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] (some (0 : M)) ![2, 1, 0, 0, 1, 1]
  decide +kernel

def sharpSub28_0_11 : GridTree := .split 3 32 sharpLeaf28_1 sharpLeaf28_0
theorem sharpSub28_0_11_ok : tree19 sharpRay28 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] sharpSub28_0_11 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay28 (1 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 64] (3 : I) 32) sharpLeaf28_1 ∧
    tree19 sharpRay28 (1 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 32) ![64, 64, 64, 64] sharpLeaf28_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (3 : I) 32 = ![64, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf28_1_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf28_0_ok

def sharpSub28_0_12 : GridTree := .split 2 32 sharpSub28_0_8 sharpSub28_0_11
theorem sharpSub28_0_12_ok : tree19 sharpRay28 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] sharpSub28_0_12 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay28 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) sharpSub28_0_8 ∧
    tree19 sharpRay28 (1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] sharpSub28_0_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub28_0_8_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub28_0_11_ok

def sharpSub28_0_13 : GridTree := .split 1 32 sharpSub28_0_5 sharpSub28_0_12
theorem sharpSub28_0_13_ok : tree19 sharpRay28 (1 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] sharpSub28_0_13 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay28 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) sharpSub28_0_5 ∧
    tree19 sharpRay28 (1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] sharpSub28_0_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub28_0_5_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub28_0_12_ok

def sharpSub28_0_14 : GridTree := .split 0 32 sharpLeaf28_7 sharpSub28_0_13
theorem sharpSub28_0_14_ok : tree19 sharpRay28 (1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] sharpSub28_0_14 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay28 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) sharpLeaf28_7 ∧
    tree19 sharpRay28 (1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] sharpSub28_0_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf28_7_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub28_0_13_ok

end MathProofs.ConcaveCoverage.Box
