import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_177 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_177_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 16] ![24, 40, 24, 32] sharpLeaf26_177 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 16, 16] ![24, 40, 24, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_176 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_176_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 24, 16] ![24, 40, 32, 24] sharpLeaf26_176 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 24, 16] ![24, 40, 32, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_175 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_175_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 24, 24] ![20, 40, 32, 32] sharpLeaf26_175 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 24, 24] ![20, 40, 32, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_174 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_174_ok : tree19 sharpRay26 (1 : ℤ) ![20, 32, 24, 24] ![24, 40, 32, 32] sharpLeaf26_174 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 32, 24, 24] ![24, 40, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_38_4 : GridTree := .split 0 20 sharpLeaf26_175 sharpLeaf26_174
theorem sharpSub26_38_4_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 24, 24] ![24, 40, 32, 32] sharpSub26_38_4 := by
  change (![16, 32, 24, 24] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 40, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 24, 24] (Function.update ![24, 40, 32, 32] (0 : I) 20) sharpLeaf26_175 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 24, 24] (0 : I) 20) ![24, 40, 32, 32] sharpLeaf26_174
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 32, 32] : IV) (0 : I) 20 = ![20, 40, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_175_ok
  · have eq : Function.update (![16, 32, 24, 24] : IV) (0 : I) 20 = ![20, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_174_ok

def sharpSub26_38_5 : GridTree := .split 3 24 sharpLeaf26_176 sharpSub26_38_4
theorem sharpSub26_38_5_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 24, 16] ![24, 40, 32, 32] sharpSub26_38_5 := by
  change (![16, 32, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 40, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 24, 16] (Function.update ![24, 40, 32, 32] (3 : I) 24) sharpLeaf26_176 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 24, 16] (3 : I) 24) ![24, 40, 32, 32] sharpSub26_38_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 32, 32] : IV) (3 : I) 24 = ![24, 40, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_176_ok
  · have eq : Function.update (![16, 32, 24, 16] : IV) (3 : I) 24 = ![16, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_38_4_ok

def sharpSub26_38_6 : GridTree := .split 2 24 sharpLeaf26_177 sharpSub26_38_5
theorem sharpSub26_38_6_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 16] ![24, 40, 32, 32] sharpSub26_38_6 := by
  change (![16, 32, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 40, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 16] (Function.update ![24, 40, 32, 32] (2 : I) 24) sharpLeaf26_177 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 16] (2 : I) 24) ![24, 40, 32, 32] sharpSub26_38_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 32, 32] : IV) (2 : I) 24 = ![24, 40, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_177_ok
  · have eq : Function.update (![16, 32, 16, 16] : IV) (2 : I) 24 = ![16, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_38_5_ok

def sharpLeaf26_173 : GridTree := .leaf (some (10 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_173_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 16, 16] ![24, 48, 24, 32] sharpLeaf26_173 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 40, 16, 16] ![24, 48, 24, 32] (some (10 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_172 : GridTree := .leaf (some (9 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_172_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 24, 16] ![24, 48, 32, 24] sharpLeaf26_172 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 40, 24, 16] ![24, 48, 32, 24] (some (9 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_171 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_171_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 24, 24] ![24, 48, 32, 32] sharpLeaf26_171 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 40, 24, 24] ![24, 48, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_38_10 : GridTree := .split 3 24 sharpLeaf26_172 sharpLeaf26_171
theorem sharpSub26_38_10_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 24, 16] ![24, 48, 32, 32] sharpSub26_38_10 := by
  change (![16, 40, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 48, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 40, 24, 16] (Function.update ![24, 48, 32, 32] (3 : I) 24) sharpLeaf26_172 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 40, 24, 16] (3 : I) 24) ![24, 48, 32, 32] sharpLeaf26_171
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 32, 32] : IV) (3 : I) 24 = ![24, 48, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_172_ok
  · have eq : Function.update (![16, 40, 24, 16] : IV) (3 : I) 24 = ![16, 40, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_171_ok

def sharpSub26_38_11 : GridTree := .split 2 24 sharpLeaf26_173 sharpSub26_38_10
theorem sharpSub26_38_11_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 16, 16] ![24, 48, 32, 32] sharpSub26_38_11 := by
  change (![16, 40, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 48, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 40, 16, 16] (Function.update ![24, 48, 32, 32] (2 : I) 24) sharpLeaf26_173 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 40, 16, 16] (2 : I) 24) ![24, 48, 32, 32] sharpSub26_38_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 32, 32] : IV) (2 : I) 24 = ![24, 48, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_173_ok
  · have eq : Function.update (![16, 40, 16, 16] : IV) (2 : I) 24 = ![16, 40, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_38_10_ok

def sharpSub26_38_12 : GridTree := .split 1 40 sharpSub26_38_6 sharpSub26_38_11
theorem sharpSub26_38_12_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 16] ![24, 48, 32, 32] sharpSub26_38_12 := by
  change (![16, 32, 16, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![24, 48, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 16] (Function.update ![24, 48, 32, 32] (1 : I) 40) sharpSub26_38_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 16] (1 : I) 40) ![24, 48, 32, 32] sharpSub26_38_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 32, 32] : IV) (1 : I) 40 = ![24, 40, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_38_6_ok
  · have eq : Function.update (![16, 32, 16, 16] : IV) (1 : I) 40 = ![16, 40, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_38_11_ok

end MathProofs.ConcaveCoverage.Box
