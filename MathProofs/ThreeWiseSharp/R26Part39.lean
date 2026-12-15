import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_170 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_170_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] ![28, 36, 20, 24] sharpLeaf26_170 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] ![28, 36, 20, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_169 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_169_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 20, 16] ![28, 36, 24, 20] sharpLeaf26_169 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 20, 16] ![28, 36, 24, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_168 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_168_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 20, 20] ![26, 36, 24, 24] sharpLeaf26_168 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 20, 20] ![26, 36, 24, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_167 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_167_ok : tree19 sharpRay26 (1 : ℤ) ![26, 32, 20, 20] ![28, 36, 24, 24] sharpLeaf26_167 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 32, 20, 20] ![28, 36, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_39_4 : GridTree := .split 0 26 sharpLeaf26_168 sharpLeaf26_167
theorem sharpSub26_39_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 20, 20] ![28, 36, 24, 24] sharpSub26_39_4 := by
  change (![24, 32, 20, 20] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 36, 24, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 20, 20] (Function.update ![28, 36, 24, 24] (0 : I) 26) sharpLeaf26_168 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 20, 20] (0 : I) 26) ![28, 36, 24, 24] sharpLeaf26_167
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 24, 24] : IV) (0 : I) 26 = ![26, 36, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_168_ok
  · have eq : Function.update (![24, 32, 20, 20] : IV) (0 : I) 26 = ![26, 32, 20, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_167_ok

def sharpSub26_39_5 : GridTree := .split 3 20 sharpLeaf26_169 sharpSub26_39_4
theorem sharpSub26_39_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 20, 16] ![28, 36, 24, 24] sharpSub26_39_5 := by
  change (![24, 32, 20, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![28, 36, 24, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 20, 16] (Function.update ![28, 36, 24, 24] (3 : I) 20) sharpLeaf26_169 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 20, 16] (3 : I) 20) ![28, 36, 24, 24] sharpSub26_39_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 24, 24] : IV) (3 : I) 20 = ![28, 36, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_169_ok
  · have eq : Function.update (![24, 32, 20, 16] : IV) (3 : I) 20 = ![24, 32, 20, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_4_ok

def sharpSub26_39_6 : GridTree := .split 2 20 sharpLeaf26_170 sharpSub26_39_5
theorem sharpSub26_39_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] ![28, 36, 24, 24] sharpSub26_39_6 := by
  change (![24, 32, 16, 16] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 36, 24, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![28, 36, 24, 24] (2 : I) 20) sharpLeaf26_170 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (2 : I) 20) ![28, 36, 24, 24] sharpSub26_39_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 36, 24, 24] : IV) (2 : I) 20 = ![28, 36, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_170_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (2 : I) 20 = ![24, 32, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_5_ok

def sharpLeaf26_166 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_166_ok : tree19 sharpRay26 (1 : ℤ) ![24, 36, 16, 16] ![28, 40, 20, 24] sharpLeaf26_166 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 36, 16, 16] ![28, 40, 20, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_165 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_165_ok : tree19 sharpRay26 (1 : ℤ) ![24, 36, 20, 16] ![28, 40, 24, 24] sharpLeaf26_165 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 36, 20, 16] ![28, 40, 24, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_39_9 : GridTree := .split 2 20 sharpLeaf26_166 sharpLeaf26_165
theorem sharpSub26_39_9_ok : tree19 sharpRay26 (1 : ℤ) ![24, 36, 16, 16] ![28, 40, 24, 24] sharpSub26_39_9 := by
  change (![24, 36, 16, 16] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 40, 24, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 36, 16, 16] (Function.update ![28, 40, 24, 24] (2 : I) 20) sharpLeaf26_166 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 36, 16, 16] (2 : I) 20) ![28, 40, 24, 24] sharpLeaf26_165
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 40, 24, 24] : IV) (2 : I) 20 = ![28, 40, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_166_ok
  · have eq : Function.update (![24, 36, 16, 16] : IV) (2 : I) 20 = ![24, 36, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_165_ok

def sharpSub26_39_10 : GridTree := .split 1 36 sharpSub26_39_6 sharpSub26_39_9
theorem sharpSub26_39_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] ![28, 40, 24, 24] sharpSub26_39_10 := by
  change (![24, 32, 16, 16] : IV) (1 : I) ≤ 36 ∧ 36 ≤ (![28, 40, 24, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![28, 40, 24, 24] (1 : I) 36) sharpSub26_39_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (1 : I) 36) ![28, 40, 24, 24] sharpSub26_39_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 40, 24, 24] : IV) (1 : I) 36 = ![28, 36, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_6_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (1 : I) 36 = ![24, 36, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_9_ok

def sharpLeaf26_164 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_164_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 16] ![32, 36, 20, 20] sharpLeaf26_164 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 16, 16] ![32, 36, 20, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_163 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_163_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 20] ![32, 36, 20, 24] sharpLeaf26_163 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 16, 20] ![32, 36, 20, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_39_13 : GridTree := .split 3 20 sharpLeaf26_164 sharpLeaf26_163
theorem sharpSub26_39_13_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 16] ![32, 36, 20, 24] sharpSub26_39_13 := by
  change (![28, 32, 16, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 36, 20, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 16] (Function.update ![32, 36, 20, 24] (3 : I) 20) sharpLeaf26_164 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 32, 16, 16] (3 : I) 20) ![32, 36, 20, 24] sharpLeaf26_163
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 36, 20, 24] : IV) (3 : I) 20 = ![32, 36, 20, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_164_ok
  · have eq : Function.update (![28, 32, 16, 16] : IV) (3 : I) 20 = ![28, 32, 16, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_163_ok

def sharpLeaf26_162 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_162_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 20, 16] ![32, 36, 24, 24] sharpLeaf26_162 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 32, 20, 16] ![32, 36, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_39_15 : GridTree := .split 2 20 sharpSub26_39_13 sharpLeaf26_162
theorem sharpSub26_39_15_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 16] ![32, 36, 24, 24] sharpSub26_39_15 := by
  change (![28, 32, 16, 16] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 36, 24, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 16] (Function.update ![32, 36, 24, 24] (2 : I) 20) sharpSub26_39_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 32, 16, 16] (2 : I) 20) ![32, 36, 24, 24] sharpLeaf26_162
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 36, 24, 24] : IV) (2 : I) 20 = ![32, 36, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_13_ok
  · have eq : Function.update (![28, 32, 16, 16] : IV) (2 : I) 20 = ![28, 32, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_162_ok

def sharpLeaf26_161 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_161_ok : tree19 sharpRay26 (1 : ℤ) ![28, 36, 16, 16] ![32, 40, 24, 24] sharpLeaf26_161 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 36, 16, 16] ![32, 40, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_39_17 : GridTree := .split 1 36 sharpSub26_39_15 sharpLeaf26_161
theorem sharpSub26_39_17_ok : tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 16] ![32, 40, 24, 24] sharpSub26_39_17 := by
  change (![28, 32, 16, 16] : IV) (1 : I) ≤ 36 ∧ 36 ≤ (![32, 40, 24, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 32, 16, 16] (Function.update ![32, 40, 24, 24] (1 : I) 36) sharpSub26_39_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 32, 16, 16] (1 : I) 36) ![32, 40, 24, 24] sharpLeaf26_161
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 24, 24] : IV) (1 : I) 36 = ![32, 36, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_15_ok
  · have eq : Function.update (![28, 32, 16, 16] : IV) (1 : I) 36 = ![28, 36, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_161_ok

def sharpSub26_39_18 : GridTree := .split 0 28 sharpSub26_39_10 sharpSub26_39_17
theorem sharpSub26_39_18_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] ![32, 40, 24, 24] sharpSub26_39_18 := by
  change (![24, 32, 16, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 24, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![32, 40, 24, 24] (0 : I) 28) sharpSub26_39_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (0 : I) 28) ![32, 40, 24, 24] sharpSub26_39_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 24, 24] : IV) (0 : I) 28 = ![28, 40, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_10_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (0 : I) 28 = ![28, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_17_ok

end MathProofs.ConcaveCoverage.Box
