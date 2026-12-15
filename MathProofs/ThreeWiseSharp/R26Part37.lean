import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_185 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_185_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 0] ![24, 48, 32, 16] sharpLeaf26_185 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 16, 0] ![24, 48, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_184 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_184_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 40, 24, 8] sharpLeaf26_184 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 40, 24, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_183 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_183_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 8] ![28, 40, 24, 16] sharpLeaf26_183 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 16, 8] ![28, 40, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_182 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_182_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 8] ![32, 40, 24, 16] sharpLeaf26_182 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 16, 8] ![32, 40, 24, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_37_4 : GridTree := .split 0 28 sharpLeaf26_183 sharpLeaf26_182
theorem sharpSub26_37_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 8] ![32, 40, 24, 16] sharpSub26_37_4 := by
  change (![24, 32, 16, 8] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 24, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 8] (Function.update ![32, 40, 24, 16] (0 : I) 28) sharpLeaf26_183 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 8] (0 : I) 28) ![32, 40, 24, 16] sharpLeaf26_182
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 24, 16] : IV) (0 : I) 28 = ![28, 40, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_183_ok
  · have eq : Function.update (![24, 32, 16, 8] : IV) (0 : I) 28 = ![28, 32, 16, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_182_ok

def sharpSub26_37_5 : GridTree := .split 3 8 sharpLeaf26_184 sharpSub26_37_4
theorem sharpSub26_37_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 40, 24, 16] sharpSub26_37_5 := by
  change (![24, 32, 16, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 24, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 0] (Function.update ![32, 40, 24, 16] (3 : I) 8) sharpLeaf26_184 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 0] (3 : I) 8) ![32, 40, 24, 16] sharpSub26_37_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 24, 16] : IV) (3 : I) 8 = ![32, 40, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_184_ok
  · have eq : Function.update (![24, 32, 16, 0] : IV) (3 : I) 8 = ![24, 32, 16, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_37_4_ok

def sharpLeaf26_181 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_181_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 0] ![32, 40, 32, 8] sharpLeaf26_181 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 24, 0] ![32, 40, 32, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_180 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_180_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 8] ![28, 40, 32, 16] sharpLeaf26_180 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 24, 8] ![28, 40, 32, 16] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_179 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_179_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 24, 8] ![32, 40, 32, 16] sharpLeaf26_179 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 24, 8] ![32, 40, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_37_9 : GridTree := .split 0 28 sharpLeaf26_180 sharpLeaf26_179
theorem sharpSub26_37_9_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 8] ![32, 40, 32, 16] sharpSub26_37_9 := by
  change (![24, 32, 24, 8] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 8] (Function.update ![32, 40, 32, 16] (0 : I) 28) sharpLeaf26_180 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 24, 8] (0 : I) 28) ![32, 40, 32, 16] sharpLeaf26_179
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 16] : IV) (0 : I) 28 = ![28, 40, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_180_ok
  · have eq : Function.update (![24, 32, 24, 8] : IV) (0 : I) 28 = ![28, 32, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_179_ok

def sharpSub26_37_10 : GridTree := .split 3 8 sharpLeaf26_181 sharpSub26_37_9
theorem sharpSub26_37_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 0] ![32, 40, 32, 16] sharpSub26_37_10 := by
  change (![24, 32, 24, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 32, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 24, 0] (Function.update ![32, 40, 32, 16] (3 : I) 8) sharpLeaf26_181 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 24, 0] (3 : I) 8) ![32, 40, 32, 16] sharpSub26_37_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 16] : IV) (3 : I) 8 = ![32, 40, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_181_ok
  · have eq : Function.update (![24, 32, 24, 0] : IV) (3 : I) 8 = ![24, 32, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_37_9_ok

def sharpSub26_37_11 : GridTree := .split 2 24 sharpSub26_37_5 sharpSub26_37_10
theorem sharpSub26_37_11_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 40, 32, 16] sharpSub26_37_11 := by
  change (![24, 32, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 32, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 0] (Function.update ![32, 40, 32, 16] (2 : I) 24) sharpSub26_37_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 0] (2 : I) 24) ![32, 40, 32, 16] sharpSub26_37_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 16] : IV) (2 : I) 24 = ![32, 40, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_37_5_ok
  · have eq : Function.update (![24, 32, 16, 0] : IV) (2 : I) 24 = ![24, 32, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_37_10_ok

def sharpLeaf26_178 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_178_ok : tree19 sharpRay26 (1 : ℤ) ![24, 40, 16, 0] ![32, 48, 32, 16] sharpLeaf26_178 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 40, 16, 0] ![32, 48, 32, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_37_13 : GridTree := .split 1 40 sharpSub26_37_11 sharpLeaf26_178
theorem sharpSub26_37_13_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 48, 32, 16] sharpSub26_37_13 := by
  change (![24, 32, 16, 0] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 32, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 0] (Function.update ![32, 48, 32, 16] (1 : I) 40) sharpSub26_37_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 0] (1 : I) 40) ![32, 48, 32, 16] sharpLeaf26_178
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 16] : IV) (1 : I) 40 = ![32, 40, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_37_11_ok
  · have eq : Function.update (![24, 32, 16, 0] : IV) (1 : I) 40 = ![24, 40, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_178_ok

def sharpSub26_37_14 : GridTree := .split 0 24 sharpLeaf26_185 sharpSub26_37_13
theorem sharpSub26_37_14_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 0] ![32, 48, 32, 16] sharpSub26_37_14 := by
  change (![16, 32, 16, 0] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 0] (Function.update ![32, 48, 32, 16] (0 : I) 24) sharpLeaf26_185 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 0] (0 : I) 24) ![32, 48, 32, 16] sharpSub26_37_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 16] : IV) (0 : I) 24 = ![24, 48, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_185_ok
  · have eq : Function.update (![16, 32, 16, 0] : IV) (0 : I) 24 = ![24, 32, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_37_13_ok

end MathProofs.ConcaveCoverage.Box
