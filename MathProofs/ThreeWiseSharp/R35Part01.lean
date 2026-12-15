import MathProofs.ThreeWiseSharp.Ray35

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf35_5 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem sharpLeaf35_5_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] ![48, 32, 32, 32] sharpLeaf35_5 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] ![48, 32, 32, 32] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def sharpLeaf35_4 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem sharpLeaf35_4_ok : tree19 sharpRay35 (-1 : ℤ) ![48, 0, 0, 0] ![64, 32, 32, 32] sharpLeaf35_4 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![48, 0, 0, 0] ![64, 32, 32, 32] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def sharpSub35_1_2 : GridTree := .split 0 48 sharpLeaf35_5 sharpLeaf35_4
theorem sharpSub35_1_2_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] sharpSub35_1_2 := by
  change (![32, 0, 0, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 32] (0 : I) 48) sharpLeaf35_5 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![32, 0, 0, 0] (0 : I) 48) ![64, 32, 32, 32] sharpLeaf35_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 32] : IV) (0 : I) 48 = ![48, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_5_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (0 : I) 48 = ![48, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_4_ok

def sharpLeaf35_3 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem sharpLeaf35_3_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] sharpLeaf35_3 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def sharpSub35_1_4 : GridTree := .split 3 32 sharpSub35_1_2 sharpLeaf35_3
theorem sharpSub35_1_4_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] sharpSub35_1_4 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) sharpSub35_1_2 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] sharpLeaf35_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_1_2_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_3_ok

def sharpLeaf35_2 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem sharpLeaf35_2_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] sharpLeaf35_2 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def sharpSub35_1_6 : GridTree := .split 2 32 sharpSub35_1_4 sharpLeaf35_2
theorem sharpSub35_1_6_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] sharpSub35_1_6 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) sharpSub35_1_4 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] sharpLeaf35_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_1_4_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_2_ok

def sharpLeaf35_1 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem sharpLeaf35_1_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] sharpLeaf35_1 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def sharpLeaf35_0 : GridTree := .leaf none ![2, 1, 1, 0, 1, 1]
theorem sharpLeaf35_0_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] sharpLeaf35_0 := by
  change leaf19 sharpRay35 (-1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] none ![2, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub35_1_9 : GridTree := .split 2 32 sharpLeaf35_1 sharpLeaf35_0
theorem sharpSub35_1_9_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] sharpSub35_1_9 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) sharpLeaf35_1 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] sharpLeaf35_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_1_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf35_0_ok

def sharpSub35_1_10 : GridTree := .split 1 32 sharpSub35_1_6 sharpSub35_1_9
theorem sharpSub35_1_10_ok : tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] sharpSub35_1_10 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay35 (-1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) sharpSub35_1_6 ∧
    tree19 sharpRay35 (-1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] sharpSub35_1_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_1_6_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub35_1_9_ok

end MathProofs.ConcaveCoverage.Box
