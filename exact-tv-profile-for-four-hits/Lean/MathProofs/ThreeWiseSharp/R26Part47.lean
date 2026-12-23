import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_118 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_118_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] ![24, 40, 48, 16] sharpLeaf26_118 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] ![24, 40, 48, 16] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_117 : GridTree := .leaf (some (9 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_117_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 32, 0] ![24, 48, 48, 16] sharpLeaf26_117 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 40, 32, 0] ![24, 48, 48, 16] (some (9 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_47_2 : GridTree := .split 1 40 sharpLeaf26_118 sharpLeaf26_117
theorem sharpSub26_47_2_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] ![24, 48, 48, 16] sharpSub26_47_2 := by
  change (![16, 32, 32, 0] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![24, 48, 48, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![24, 48, 48, 16] (1 : I) 40) sharpLeaf26_118 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (1 : I) 40) ![24, 48, 48, 16] sharpLeaf26_117
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 48, 16] : IV) (1 : I) 40 = ![24, 40, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_118_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (1 : I) 40 = ![16, 40, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_117_ok

def sharpLeaf26_116 : GridTree := .leaf (some (9 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_116_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 40, 40, 8] sharpLeaf26_116 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 40, 40, 8] (some (9 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_115 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_115_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 8] ![32, 40, 40, 16] sharpLeaf26_115 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 32, 8] ![32, 40, 40, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_5 : GridTree := .split 3 8 sharpLeaf26_116 sharpLeaf26_115
theorem sharpSub26_47_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 40, 40, 16] sharpSub26_47_5 := by
  change (![24, 32, 32, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 40, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 0] (Function.update ![32, 40, 40, 16] (3 : I) 8) sharpLeaf26_116 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 32, 0] (3 : I) 8) ![32, 40, 40, 16] sharpLeaf26_115
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 40, 16] : IV) (3 : I) 8 = ![32, 40, 40, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_116_ok
  · have eq : Function.update (![24, 32, 32, 0] : IV) (3 : I) 8 = ![24, 32, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_115_ok

def sharpLeaf26_114 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_114_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 40, 0] ![32, 40, 48, 16] sharpLeaf26_114 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 40, 0] ![32, 40, 48, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_47_7 : GridTree := .split 2 40 sharpSub26_47_5 sharpLeaf26_114
theorem sharpSub26_47_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 40, 48, 16] sharpSub26_47_7 := by
  change (![24, 32, 32, 0] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 40, 48, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 0] (Function.update ![32, 40, 48, 16] (2 : I) 40) sharpSub26_47_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 32, 0] (2 : I) 40) ![32, 40, 48, 16] sharpLeaf26_114
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 48, 16] : IV) (2 : I) 40 = ![32, 40, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_5_ok
  · have eq : Function.update (![24, 32, 32, 0] : IV) (2 : I) 40 = ![24, 32, 40, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_114_ok

def sharpLeaf26_113 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_113_ok : tree19 sharpRay26 (1 : ℤ) ![24, 40, 32, 0] ![32, 48, 48, 16] sharpLeaf26_113 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 40, 32, 0] ![32, 48, 48, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_9 : GridTree := .split 1 40 sharpSub26_47_7 sharpLeaf26_113
theorem sharpSub26_47_9_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 0] ![32, 48, 48, 16] sharpSub26_47_9 := by
  change (![24, 32, 32, 0] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 48, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 0] (Function.update ![32, 48, 48, 16] (1 : I) 40) sharpSub26_47_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 32, 0] (1 : I) 40) ![32, 48, 48, 16] sharpLeaf26_113
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 48, 16] : IV) (1 : I) 40 = ![32, 40, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_7_ok
  · have eq : Function.update (![24, 32, 32, 0] : IV) (1 : I) 40 = ![24, 40, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_113_ok

def sharpSub26_47_10 : GridTree := .split 0 24 sharpSub26_47_2 sharpSub26_47_9
theorem sharpSub26_47_10_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 48, 16] sharpSub26_47_10 := by
  change (![16, 32, 32, 0] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 48, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 48, 48, 16] (0 : I) 24) sharpSub26_47_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (0 : I) 24) ![32, 48, 48, 16] sharpSub26_47_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 48, 16] : IV) (0 : I) 24 = ![24, 48, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_2_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (0 : I) 24 = ![24, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_9_ok

def sharpLeaf26_112 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_112_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] ![20, 40, 40, 24] sharpLeaf26_112 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] ![20, 40, 40, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_111 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_111_ok : tree19 sharpRay26 (1 : ℤ) ![20, 32, 32, 16] ![24, 40, 40, 24] sharpLeaf26_111 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 32, 32, 16] ![24, 40, 40, 24] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_13 : GridTree := .split 0 20 sharpLeaf26_112 sharpLeaf26_111
theorem sharpSub26_47_13_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] ![24, 40, 40, 24] sharpSub26_47_13 := by
  change (![16, 32, 32, 16] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 40, 40, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![24, 40, 40, 24] (0 : I) 20) sharpLeaf26_112 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (0 : I) 20) ![24, 40, 40, 24] sharpLeaf26_111
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 40, 24] : IV) (0 : I) 20 = ![20, 40, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_112_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (0 : I) 20 = ![20, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_111_ok

def sharpLeaf26_110 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_110_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 24] ![24, 40, 40, 32] sharpLeaf26_110 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 32, 24] ![24, 40, 40, 32] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_15 : GridTree := .split 3 24 sharpSub26_47_13 sharpLeaf26_110
theorem sharpSub26_47_15_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] ![24, 40, 40, 32] sharpSub26_47_15 := by
  change (![16, 32, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 40, 40, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![24, 40, 40, 32] (3 : I) 24) sharpSub26_47_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (3 : I) 24) ![24, 40, 40, 32] sharpLeaf26_110
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 40, 32] : IV) (3 : I) 24 = ![24, 40, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_13_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (3 : I) 24 = ![16, 32, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_110_ok

def sharpLeaf26_109 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_109_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 40, 16] ![24, 40, 48, 32] sharpLeaf26_109 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 40, 16] ![24, 40, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_17 : GridTree := .split 2 40 sharpSub26_47_15 sharpLeaf26_109
theorem sharpSub26_47_17_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] ![24, 40, 48, 32] sharpSub26_47_17 := by
  change (![16, 32, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 40, 48, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![24, 40, 48, 32] (2 : I) 40) sharpSub26_47_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (2 : I) 40) ![24, 40, 48, 32] sharpLeaf26_109
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 40, 48, 32] : IV) (2 : I) 40 = ![24, 40, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_15_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (2 : I) 40 = ![16, 32, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_109_ok

def sharpLeaf26_108 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_108_ok : tree19 sharpRay26 (1 : ℤ) ![16, 40, 32, 16] ![24, 48, 48, 32] sharpLeaf26_108 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 40, 32, 16] ![24, 48, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_19 : GridTree := .split 1 40 sharpSub26_47_17 sharpLeaf26_108
theorem sharpSub26_47_19_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] ![24, 48, 48, 32] sharpSub26_47_19 := by
  change (![16, 32, 32, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![24, 48, 48, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![24, 48, 48, 32] (1 : I) 40) sharpSub26_47_17 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (1 : I) 40) ![24, 48, 48, 32] sharpLeaf26_108
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 48, 48, 32] : IV) (1 : I) 40 = ![24, 40, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_17_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (1 : I) 40 = ![16, 40, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_108_ok

def sharpLeaf26_107 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_107_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 32, 16] ![32, 48, 48, 32] sharpLeaf26_107 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 32, 32, 16] ![32, 48, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_21 : GridTree := .split 0 24 sharpSub26_47_19 sharpLeaf26_107
theorem sharpSub26_47_21_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] ![32, 48, 48, 32] sharpSub26_47_21 := by
  change (![16, 32, 32, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 48, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 16] (Function.update ![32, 48, 48, 32] (0 : I) 24) sharpSub26_47_19 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 16] (0 : I) 24) ![32, 48, 48, 32] sharpLeaf26_107
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 48, 32] : IV) (0 : I) 24 = ![24, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_19_ok
  · have eq : Function.update (![16, 32, 32, 16] : IV) (0 : I) 24 = ![24, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_107_ok

def sharpSub26_47_22 : GridTree := .split 3 16 sharpSub26_47_10 sharpSub26_47_21
theorem sharpSub26_47_22_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 48, 32] sharpSub26_47_22 := by
  change (![16, 32, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 48, 48, 32] (3 : I) 16) sharpSub26_47_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (3 : I) 16) ![32, 48, 48, 32] sharpSub26_47_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 48, 32] : IV) (3 : I) 16 = ![32, 48, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_10_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (3 : I) 16 = ![16, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_21_ok

def sharpLeaf26_106 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_106_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 48, 0] ![32, 48, 64, 32] sharpLeaf26_106 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 32, 48, 0] ![32, 48, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_24 : GridTree := .split 2 48 sharpSub26_47_22 sharpLeaf26_106
theorem sharpSub26_47_24_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 64, 32] sharpSub26_47_24 := by
  change (![16, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 48, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 48, 64, 32] (2 : I) 48) sharpSub26_47_22 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (2 : I) 48) ![32, 48, 64, 32] sharpLeaf26_106
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 64, 32] : IV) (2 : I) 48 = ![32, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_22_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (2 : I) 48 = ![16, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_106_ok

def sharpLeaf26_105 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_105_ok : tree19 sharpRay26 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] sharpLeaf26_105 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_47_26 : GridTree := .split 1 48 sharpSub26_47_24 sharpLeaf26_105
theorem sharpSub26_47_26_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] ![32, 64, 64, 32] sharpSub26_47_26 := by
  change (![16, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 64, 64, 32] (1 : I) 48) sharpSub26_47_24 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 32, 0] (1 : I) 48) ![32, 64, 64, 32] sharpLeaf26_105
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (1 : I) 48 = ![32, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_24_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (1 : I) 48 = ![16, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_105_ok

end MathProofs.ConcaveCoverage.Box
