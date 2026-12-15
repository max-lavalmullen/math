import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_142 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_142_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 32] ![16, 48, 16, 64] sharpLeaf26_142 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 0, 32] ![16, 48, 16, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_141 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_141_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 16, 32] ![16, 48, 32, 48] sharpLeaf26_141 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 16, 32] ![16, 48, 32, 48] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_140 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_140_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 16, 48] ![16, 48, 32, 64] sharpLeaf26_140 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 16, 48] ![16, 48, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_44_3 : GridTree := .split 3 48 sharpLeaf26_141 sharpLeaf26_140
theorem sharpSub26_44_3_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 16, 32] ![16, 48, 32, 64] sharpSub26_44_3 := by
  change (![0, 32, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 16, 32] (Function.update ![16, 48, 32, 64] (3 : I) 48) sharpLeaf26_141 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 16, 32] (3 : I) 48) ![16, 48, 32, 64] sharpLeaf26_140
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 32, 64] : IV) (3 : I) 48 = ![16, 48, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_141_ok
  · have eq : Function.update (![0, 32, 16, 32] : IV) (3 : I) 48 = ![0, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_140_ok

def sharpSub26_44_4 : GridTree := .split 2 16 sharpLeaf26_142 sharpSub26_44_3
theorem sharpSub26_44_4_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 32] ![16, 48, 32, 64] sharpSub26_44_4 := by
  change (![0, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![16, 48, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 32] (Function.update ![16, 48, 32, 64] (2 : I) 16) sharpLeaf26_142 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 0, 32] (2 : I) 16) ![16, 48, 32, 64] sharpSub26_44_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 32, 64] : IV) (2 : I) 16 = ![16, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_142_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (2 : I) 16 = ![0, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_44_3_ok

def sharpLeaf26_139 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_139_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 0, 32] ![16, 64, 16, 64] sharpLeaf26_139 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 48, 0, 32] ![16, 64, 16, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_138 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_138_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 16, 32] ![16, 64, 32, 48] sharpLeaf26_138 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 48, 16, 32] ![16, 64, 32, 48] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_137 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_137_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 16, 48] ![16, 64, 32, 64] sharpLeaf26_137 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 48, 16, 48] ![16, 64, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_44_8 : GridTree := .split 3 48 sharpLeaf26_138 sharpLeaf26_137
theorem sharpSub26_44_8_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 16, 32] ![16, 64, 32, 64] sharpSub26_44_8 := by
  change (![0, 48, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 48, 16, 32] (Function.update ![16, 64, 32, 64] (3 : I) 48) sharpLeaf26_138 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 48, 16, 32] (3 : I) 48) ![16, 64, 32, 64] sharpLeaf26_137
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 32, 64] : IV) (3 : I) 48 = ![16, 64, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_138_ok
  · have eq : Function.update (![0, 48, 16, 32] : IV) (3 : I) 48 = ![0, 48, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_137_ok

def sharpSub26_44_9 : GridTree := .split 2 16 sharpLeaf26_139 sharpSub26_44_8
theorem sharpSub26_44_9_ok : tree19 sharpRay26 (1 : ℤ) ![0, 48, 0, 32] ![16, 64, 32, 64] sharpSub26_44_9 := by
  change (![0, 48, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![16, 64, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 48, 0, 32] (Function.update ![16, 64, 32, 64] (2 : I) 16) sharpLeaf26_139 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 48, 0, 32] (2 : I) 16) ![16, 64, 32, 64] sharpSub26_44_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 32, 64] : IV) (2 : I) 16 = ![16, 64, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_139_ok
  · have eq : Function.update (![0, 48, 0, 32] : IV) (2 : I) 16 = ![0, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_44_8_ok

def sharpSub26_44_10 : GridTree := .split 1 48 sharpSub26_44_4 sharpSub26_44_9
theorem sharpSub26_44_10_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] sharpSub26_44_10 := by
  change (![0, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 32] (Function.update ![16, 64, 32, 64] (1 : I) 48) sharpSub26_44_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 0, 32] (1 : I) 48) ![16, 64, 32, 64] sharpSub26_44_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 32, 64] : IV) (1 : I) 48 = ![16, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_44_4_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (1 : I) 48 = ![0, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_44_9_ok

end MathProofs.ConcaveCoverage.Box
