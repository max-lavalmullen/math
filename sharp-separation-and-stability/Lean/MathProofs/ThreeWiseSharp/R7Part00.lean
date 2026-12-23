import MathProofs.ThreeWiseSharp.Ray7

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf7_6 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem sharpLeaf7_6_ok : tree19 sharpRay7 (0 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] sharpLeaf7_6 := by
  change leaf19 sharpRay7 (0 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf7_5 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem sharpLeaf7_5_ok : tree19 sharpRay7 (0 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] sharpLeaf7_5 := by
  change leaf19 sharpRay7 (0 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf7_4 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem sharpLeaf7_4_ok : tree19 sharpRay7 (0 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] sharpLeaf7_4 := by
  change leaf19 sharpRay7 (0 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf7_3 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem sharpLeaf7_3_ok : tree19 sharpRay7 (0 : ℤ) ![32, 32, 32, 0] ![48, 64, 64, 32] sharpLeaf7_3 := by
  change leaf19 sharpRay7 (0 : ℤ) ![32, 32, 32, 0] ![48, 64, 64, 32] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf7_2 : GridTree := .leaf none ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf7_2_ok : tree19 sharpRay7 (0 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] sharpLeaf7_2 := by
  change leaf19 sharpRay7 (0 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] none ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub7_0_5 : GridTree := .split 0 48 sharpLeaf7_3 sharpLeaf7_2
theorem sharpSub7_0_5_ok : tree19 sharpRay7 (0 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 32] sharpSub7_0_5 := by
  change (![32, 32, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay7 (0 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 32] (0 : I) 48) sharpLeaf7_3 ∧
    tree19 sharpRay7 (0 : ℤ) (Function.update ![32, 32, 32, 0] (0 : I) 48) ![64, 64, 64, 32] sharpLeaf7_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 32] : IV) (0 : I) 48 = ![48, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf7_3_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (0 : I) 48 = ![48, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf7_2_ok

def sharpLeaf7_1 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem sharpLeaf7_1_ok : tree19 sharpRay7 (0 : ℤ) ![32, 32, 32, 32] ![48, 64, 64, 64] sharpLeaf7_1 := by
  change leaf19 sharpRay7 (0 : ℤ) ![32, 32, 32, 32] ![48, 64, 64, 64] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf7_0 : GridTree := .leaf none ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf7_0_ok : tree19 sharpRay7 (0 : ℤ) ![48, 32, 32, 32] ![64, 64, 64, 64] sharpLeaf7_0 := by
  change leaf19 sharpRay7 (0 : ℤ) ![48, 32, 32, 32] ![64, 64, 64, 64] none ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub7_0_8 : GridTree := .split 0 48 sharpLeaf7_1 sharpLeaf7_0
theorem sharpSub7_0_8_ok : tree19 sharpRay7 (0 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] sharpSub7_0_8 := by
  change (![32, 32, 32, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay7 (0 : ℤ) ![32, 32, 32, 32] (Function.update ![64, 64, 64, 64] (0 : I) 48) sharpLeaf7_1 ∧
    tree19 sharpRay7 (0 : ℤ) (Function.update ![32, 32, 32, 32] (0 : I) 48) ![64, 64, 64, 64] sharpLeaf7_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 48 = ![48, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf7_1_ok
  · have eq : Function.update (![32, 32, 32, 32] : IV) (0 : I) 48 = ![48, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf7_0_ok

def sharpSub7_0_9 : GridTree := .split 3 32 sharpSub7_0_5 sharpSub7_0_8
theorem sharpSub7_0_9_ok : tree19 sharpRay7 (0 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] sharpSub7_0_9 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay7 (0 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 64] (3 : I) 32) sharpSub7_0_5 ∧
    tree19 sharpRay7 (0 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 32) ![64, 64, 64, 64] sharpSub7_0_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (3 : I) 32 = ![64, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub7_0_5_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub7_0_8_ok

def sharpSub7_0_10 : GridTree := .split 2 32 sharpLeaf7_4 sharpSub7_0_9
theorem sharpSub7_0_10_ok : tree19 sharpRay7 (0 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] sharpSub7_0_10 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay7 (0 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) sharpLeaf7_4 ∧
    tree19 sharpRay7 (0 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] sharpSub7_0_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf7_4_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub7_0_9_ok

def sharpSub7_0_11 : GridTree := .split 1 32 sharpLeaf7_5 sharpSub7_0_10
theorem sharpSub7_0_11_ok : tree19 sharpRay7 (0 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] sharpSub7_0_11 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay7 (0 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) sharpLeaf7_5 ∧
    tree19 sharpRay7 (0 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] sharpSub7_0_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf7_5_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub7_0_10_ok

def sharpSub7_0_12 : GridTree := .split 0 32 sharpLeaf7_6 sharpSub7_0_11
theorem sharpSub7_0_12_ok : tree19 sharpRay7 (0 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] sharpSub7_0_12 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay7 (0 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) sharpLeaf7_6 ∧
    tree19 sharpRay7 (0 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] sharpSub7_0_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf7_6_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub7_0_11_ok

end MathProofs.ConcaveCoverage.Box
