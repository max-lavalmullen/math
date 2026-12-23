import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_215 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_215_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 32] ![16, 16, 64, 64] sharpLeaf26_215 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 0, 32, 32] ![16, 16, 64, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_214 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_214_ok : tree19 sharpRay26 (1 : ℤ) ![0, 16, 32, 32] ![16, 32, 48, 48] sharpLeaf26_214 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 16, 32, 32] ![16, 32, 48, 48] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_213 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_213_ok : tree19 sharpRay26 (1 : ℤ) ![0, 16, 32, 48] ![16, 32, 48, 64] sharpLeaf26_213 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 16, 32, 48] ![16, 32, 48, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_32_3 : GridTree := .split 3 48 sharpLeaf26_214 sharpLeaf26_213
theorem sharpSub26_32_3_ok : tree19 sharpRay26 (1 : ℤ) ![0, 16, 32, 32] ![16, 32, 48, 64] sharpSub26_32_3 := by
  change (![0, 16, 32, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 32, 48, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 16, 32, 32] (Function.update ![16, 32, 48, 64] (3 : I) 48) sharpLeaf26_214 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 16, 32, 32] (3 : I) 48) ![16, 32, 48, 64] sharpLeaf26_213
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 48, 64] : IV) (3 : I) 48 = ![16, 32, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_214_ok
  · have eq : Function.update (![0, 16, 32, 32] : IV) (3 : I) 48 = ![0, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_213_ok

def sharpLeaf26_212 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_212_ok : tree19 sharpRay26 (1 : ℤ) ![0, 16, 48, 32] ![16, 32, 64, 48] sharpLeaf26_212 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 16, 48, 32] ![16, 32, 64, 48] (some (0 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpLeaf26_211 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_211_ok : tree19 sharpRay26 (1 : ℤ) ![0, 16, 48, 48] ![16, 32, 64, 64] sharpLeaf26_211 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 16, 48, 48] ![16, 32, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_32_6 : GridTree := .split 3 48 sharpLeaf26_212 sharpLeaf26_211
theorem sharpSub26_32_6_ok : tree19 sharpRay26 (1 : ℤ) ![0, 16, 48, 32] ![16, 32, 64, 64] sharpSub26_32_6 := by
  change (![0, 16, 48, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 16, 48, 32] (Function.update ![16, 32, 64, 64] (3 : I) 48) sharpLeaf26_212 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 16, 48, 32] (3 : I) 48) ![16, 32, 64, 64] sharpLeaf26_211
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 64, 64] : IV) (3 : I) 48 = ![16, 32, 64, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_212_ok
  · have eq : Function.update (![0, 16, 48, 32] : IV) (3 : I) 48 = ![0, 16, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_211_ok

def sharpSub26_32_7 : GridTree := .split 2 48 sharpSub26_32_3 sharpSub26_32_6
theorem sharpSub26_32_7_ok : tree19 sharpRay26 (1 : ℤ) ![0, 16, 32, 32] ![16, 32, 64, 64] sharpSub26_32_7 := by
  change (![0, 16, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 16, 32, 32] (Function.update ![16, 32, 64, 64] (2 : I) 48) sharpSub26_32_3 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 16, 32, 32] (2 : I) 48) ![16, 32, 64, 64] sharpSub26_32_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 64, 64] : IV) (2 : I) 48 = ![16, 32, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_32_3_ok
  · have eq : Function.update (![0, 16, 32, 32] : IV) (2 : I) 48 = ![0, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_32_6_ok

def sharpSub26_32_8 : GridTree := .split 1 16 sharpLeaf26_215 sharpSub26_32_7
theorem sharpSub26_32_8_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 32] ![16, 32, 64, 64] sharpSub26_32_8 := by
  change (![0, 0, 32, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![16, 32, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 32] (Function.update ![16, 32, 64, 64] (1 : I) 16) sharpLeaf26_215 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 32, 32] (1 : I) 16) ![16, 32, 64, 64] sharpSub26_32_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 64, 64] : IV) (1 : I) 16 = ![16, 16, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_215_ok
  · have eq : Function.update (![0, 0, 32, 32] : IV) (1 : I) 16 = ![0, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_32_7_ok

end MathProofs.ConcaveCoverage.Box
