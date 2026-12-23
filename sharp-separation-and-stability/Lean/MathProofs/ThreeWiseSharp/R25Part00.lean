import MathProofs.ThreeWiseSharp.Ray25

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf25_45 : GridTree := .leaf (some (15 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_45_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] sharpLeaf25_45 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] (some (15 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_44 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_44_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] sharpLeaf25_44 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpSub25_0_2 : GridTree := .split 3 32 sharpLeaf25_45 sharpLeaf25_44
theorem sharpSub25_0_2_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 64] sharpSub25_0_2 := by
  change (![0, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) sharpLeaf25_45 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] sharpLeaf25_44
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_45_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_44_ok

def sharpLeaf25_43 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_43_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] sharpLeaf25_43 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_42 : GridTree := .leaf (some (9 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_42_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 32, 32] ![16, 32, 64, 64] sharpLeaf25_42 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 0, 32, 32] ![16, 32, 64, 64] (some (9 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_41 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_41_ok : tree19 sharpRay25 (2 : ℤ) ![16, 0, 32, 32] ![32, 16, 64, 64] sharpLeaf25_41 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 0, 32, 32] ![32, 16, 64, 64] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_40 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_40_ok : tree19 sharpRay25 (2 : ℤ) ![16, 16, 32, 32] ![32, 32, 48, 64] sharpLeaf25_40 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 16, 32, 32] ![32, 32, 48, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_39 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_39_ok : tree19 sharpRay25 (2 : ℤ) ![16, 16, 48, 32] ![32, 32, 64, 64] sharpLeaf25_39 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 16, 48, 32] ![32, 32, 64, 64] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_0_8 : GridTree := .split 2 48 sharpLeaf25_40 sharpLeaf25_39
theorem sharpSub25_0_8_ok : tree19 sharpRay25 (2 : ℤ) ![16, 16, 32, 32] ![32, 32, 64, 64] sharpSub25_0_8 := by
  change (![16, 16, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![16, 16, 32, 32] (Function.update ![32, 32, 64, 64] (2 : I) 48) sharpLeaf25_40 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![16, 16, 32, 32] (2 : I) 48) ![32, 32, 64, 64] sharpLeaf25_39
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 48 = ![32, 32, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_40_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (2 : I) 48 = ![16, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_39_ok

def sharpSub25_0_9 : GridTree := .split 1 16 sharpLeaf25_41 sharpSub25_0_8
theorem sharpSub25_0_9_ok : tree19 sharpRay25 (2 : ℤ) ![16, 0, 32, 32] ![32, 32, 64, 64] sharpSub25_0_9 := by
  change (![16, 0, 32, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 32, 64, 64] (1 : I) 16) sharpLeaf25_41 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![16, 0, 32, 32] (1 : I) 16) ![32, 32, 64, 64] sharpSub25_0_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (1 : I) 16 = ![32, 16, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_41_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (1 : I) 16 = ![16, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_0_8_ok

def sharpSub25_0_10 : GridTree := .split 0 16 sharpLeaf25_42 sharpSub25_0_9
theorem sharpSub25_0_10_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] sharpSub25_0_10 := by
  change (![0, 0, 32, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 0, 32, 32] (Function.update ![32, 32, 64, 64] (0 : I) 16) sharpLeaf25_42 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 0, 32, 32] (0 : I) 16) ![32, 32, 64, 64] sharpSub25_0_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (0 : I) 16 = ![16, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_42_ok
  · have eq : Function.update (![0, 0, 32, 32] : IV) (0 : I) 16 = ![16, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_0_9_ok

def sharpSub25_0_11 : GridTree := .split 3 32 sharpLeaf25_43 sharpSub25_0_10
theorem sharpSub25_0_11_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 64] sharpSub25_0_11 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) sharpLeaf25_43 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] sharpSub25_0_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_43_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_0_10_ok

def sharpSub25_0_12 : GridTree := .split 2 32 sharpSub25_0_2 sharpSub25_0_11
theorem sharpSub25_0_12_ok : tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 32, 64, 64] sharpSub25_0_12 := by
  change (![0, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) sharpSub25_0_2 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] sharpSub25_0_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_0_2_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_0_11_ok

end MathProofs.ConcaveCoverage.Box
