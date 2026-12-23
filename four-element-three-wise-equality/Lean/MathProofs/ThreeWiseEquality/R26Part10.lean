import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_219 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_219_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] ![24, 24, 24, 48] isoLeaf26_219 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] ![24, 24, 24, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_218 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_218_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 24, 32] ![24, 24, 32, 40] isoLeaf26_218 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 24, 32] ![24, 24, 32, 40] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_217 : GridTree := .leaf (some (12 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_217_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 24, 40] ![24, 24, 32, 48] isoLeaf26_217 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 24, 40] ![24, 24, 32, 48] (some (12 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_10_3 : GridTree := .split 3 40 isoLeaf26_218 isoLeaf26_217
theorem isoSub26_10_3_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 24, 32] ![24, 24, 32, 48] isoSub26_10_3 := by
  change (![16, 16, 24, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 24, 32, 48] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 24, 32] (Function.update ![24, 24, 32, 48] (3 : I) 40) isoLeaf26_218 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 24, 32] (3 : I) 40) ![24, 24, 32, 48] isoLeaf26_217
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 32, 48] : IV) (3 : I) 40 = ![24, 24, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_218_ok
  · have eq : Function.update (![16, 16, 24, 32] : IV) (3 : I) 40 = ![16, 16, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_217_ok

def isoSub26_10_4 : GridTree := .split 2 24 isoLeaf26_219 isoSub26_10_3
theorem isoSub26_10_4_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] ![24, 24, 32, 48] isoSub26_10_4 := by
  change (![16, 16, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 24, 32, 48] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] (Function.update ![24, 24, 32, 48] (2 : I) 24) isoLeaf26_219 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 16, 32] (2 : I) 24) ![24, 24, 32, 48] isoSub26_10_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 32, 48] : IV) (2 : I) 24 = ![24, 24, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_219_ok
  · have eq : Function.update (![16, 16, 16, 32] : IV) (2 : I) 24 = ![16, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_10_3_ok

def isoLeaf26_216 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_216_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 32] ![24, 32, 24, 40] isoLeaf26_216 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 16, 32] ![24, 32, 24, 40] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_215 : GridTree := .leaf (some (10 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_215_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 40] ![24, 32, 24, 48] isoLeaf26_215 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 16, 40] ![24, 32, 24, 48] (some (10 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_10_7 : GridTree := .split 3 40 isoLeaf26_216 isoLeaf26_215
theorem isoSub26_10_7_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 32] ![24, 32, 24, 48] isoSub26_10_7 := by
  change (![16, 24, 16, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 32, 24, 48] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 32] (Function.update ![24, 32, 24, 48] (3 : I) 40) isoLeaf26_216 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 16, 32] (3 : I) 40) ![24, 32, 24, 48] isoLeaf26_215
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 24, 48] : IV) (3 : I) 40 = ![24, 32, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_216_ok
  · have eq : Function.update (![16, 24, 16, 32] : IV) (3 : I) 40 = ![16, 24, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_215_ok

def isoLeaf26_214 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_214_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 32] ![20, 32, 32, 40] isoLeaf26_214 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 24, 32] ![20, 32, 32, 40] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_213 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_213_ok : tree7 strictRay26 (1 : ℤ) ![20, 24, 24, 32] ![24, 32, 32, 40] isoLeaf26_213 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 24, 24, 32] ![24, 32, 32, 40] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_10_10 : GridTree := .split 0 20 isoLeaf26_214 isoLeaf26_213
theorem isoSub26_10_10_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 32] ![24, 32, 32, 40] isoSub26_10_10 := by
  change (![16, 24, 24, 32] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 32, 32, 40] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 32] (Function.update ![24, 32, 32, 40] (0 : I) 20) isoLeaf26_214 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 24, 32] (0 : I) 20) ![24, 32, 32, 40] isoLeaf26_213
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 40] : IV) (0 : I) 20 = ![20, 32, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_214_ok
  · have eq : Function.update (![16, 24, 24, 32] : IV) (0 : I) 20 = ![20, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_213_ok

def isoLeaf26_212 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_212_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 40] ![24, 32, 32, 48] isoLeaf26_212 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 24, 40] ![24, 32, 32, 48] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_10_12 : GridTree := .split 3 40 isoSub26_10_10 isoLeaf26_212
theorem isoSub26_10_12_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 32] ![24, 32, 32, 48] isoSub26_10_12 := by
  change (![16, 24, 24, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 32, 32, 48] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 32] (Function.update ![24, 32, 32, 48] (3 : I) 40) isoSub26_10_10 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 24, 32] (3 : I) 40) ![24, 32, 32, 48] isoLeaf26_212
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 48] : IV) (3 : I) 40 = ![24, 32, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_10_10_ok
  · have eq : Function.update (![16, 24, 24, 32] : IV) (3 : I) 40 = ![16, 24, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_212_ok

def isoSub26_10_13 : GridTree := .split 2 24 isoSub26_10_7 isoSub26_10_12
theorem isoSub26_10_13_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 32] ![24, 32, 32, 48] isoSub26_10_13 := by
  change (![16, 24, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 48] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 32] (Function.update ![24, 32, 32, 48] (2 : I) 24) isoSub26_10_7 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 16, 32] (2 : I) 24) ![24, 32, 32, 48] isoSub26_10_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 48] : IV) (2 : I) 24 = ![24, 32, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_10_7_ok
  · have eq : Function.update (![16, 24, 16, 32] : IV) (2 : I) 24 = ![16, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_10_12_ok

def isoSub26_10_14 : GridTree := .split 1 24 isoSub26_10_4 isoSub26_10_13
theorem isoSub26_10_14_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] ![24, 32, 32, 48] isoSub26_10_14 := by
  change (![16, 16, 16, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] (Function.update ![24, 32, 32, 48] (1 : I) 24) isoSub26_10_4 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 16, 32] (1 : I) 24) ![24, 32, 32, 48] isoSub26_10_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 48] : IV) (1 : I) 24 = ![24, 24, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_10_4_ok
  · have eq : Function.update (![16, 16, 16, 32] : IV) (1 : I) 24 = ![16, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_10_13_ok

end MathProofs.ConcaveCoverage.Box
