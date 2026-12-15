import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_269 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_269_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 16] ![24, 24, 32, 32] isoLeaf26_269 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 16, 16] ![24, 24, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_268 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_268_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 16] ![24, 32, 24, 32] isoLeaf26_268 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 16, 16] ![24, 32, 24, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_267 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_267_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 16] ![24, 32, 32, 24] isoLeaf26_267 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 24, 16] ![24, 32, 32, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_266 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_266_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 24] ![20, 32, 32, 32] isoLeaf26_266 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 24, 24, 24] ![20, 32, 32, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_265 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_265_ok : tree7 strictRay26 (1 : ℤ) ![20, 24, 24, 24] ![24, 28, 32, 32] isoLeaf26_265 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 24, 24, 24] ![24, 28, 32, 32] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_264 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_264_ok : tree7 strictRay26 (1 : ℤ) ![20, 28, 24, 24] ![24, 32, 28, 32] isoLeaf26_264 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 28, 24, 24] ![24, 32, 28, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_263 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_263_ok : tree7 strictRay26 (1 : ℤ) ![20, 28, 28, 24] ![24, 32, 32, 32] isoLeaf26_263 := by
  change leaf7 strictRay26 (1 : ℤ) ![20, 28, 28, 24] ![24, 32, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_4_7 : GridTree := .split 2 28 isoLeaf26_264 isoLeaf26_263
theorem isoSub26_4_7_ok : tree7 strictRay26 (1 : ℤ) ![20, 28, 24, 24] ![24, 32, 32, 32] isoSub26_4_7 := by
  change (![20, 28, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![24, 32, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![20, 28, 24, 24] (Function.update ![24, 32, 32, 32] (2 : I) 28) isoLeaf26_264 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![20, 28, 24, 24] (2 : I) 28) ![24, 32, 32, 32] isoLeaf26_263
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (2 : I) 28 = ![24, 32, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_264_ok
  · have eq : Function.update (![20, 28, 24, 24] : IV) (2 : I) 28 = ![20, 28, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_263_ok

def isoSub26_4_8 : GridTree := .split 1 28 isoLeaf26_265 isoSub26_4_7
theorem isoSub26_4_8_ok : tree7 strictRay26 (1 : ℤ) ![20, 24, 24, 24] ![24, 32, 32, 32] isoSub26_4_8 := by
  change (![20, 24, 24, 24] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![24, 32, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![20, 24, 24, 24] (Function.update ![24, 32, 32, 32] (1 : I) 28) isoLeaf26_265 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![20, 24, 24, 24] (1 : I) 28) ![24, 32, 32, 32] isoSub26_4_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (1 : I) 28 = ![24, 28, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_265_ok
  · have eq : Function.update (![20, 24, 24, 24] : IV) (1 : I) 28 = ![20, 28, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_4_7_ok

def isoSub26_4_9 : GridTree := .split 0 20 isoLeaf26_266 isoSub26_4_8
theorem isoSub26_4_9_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 24] ![24, 32, 32, 32] isoSub26_4_9 := by
  change (![16, 24, 24, 24] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 32, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 24] (Function.update ![24, 32, 32, 32] (0 : I) 20) isoLeaf26_266 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 24, 24] (0 : I) 20) ![24, 32, 32, 32] isoSub26_4_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (0 : I) 20 = ![20, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_266_ok
  · have eq : Function.update (![16, 24, 24, 24] : IV) (0 : I) 20 = ![20, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_4_8_ok

def isoSub26_4_10 : GridTree := .split 3 24 isoLeaf26_267 isoSub26_4_9
theorem isoSub26_4_10_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 16] ![24, 32, 32, 32] isoSub26_4_10 := by
  change (![16, 24, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 24, 16] (Function.update ![24, 32, 32, 32] (3 : I) 24) isoLeaf26_267 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 24, 16] (3 : I) 24) ![24, 32, 32, 32] isoSub26_4_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (3 : I) 24 = ![24, 32, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_267_ok
  · have eq : Function.update (![16, 24, 24, 16] : IV) (3 : I) 24 = ![16, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_4_9_ok

def isoSub26_4_11 : GridTree := .split 2 24 isoLeaf26_268 isoSub26_4_10
theorem isoSub26_4_11_ok : tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 16] ![24, 32, 32, 32] isoSub26_4_11 := by
  change (![16, 24, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 24, 16, 16] (Function.update ![24, 32, 32, 32] (2 : I) 24) isoLeaf26_268 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 24, 16, 16] (2 : I) 24) ![24, 32, 32, 32] isoSub26_4_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (2 : I) 24 = ![24, 32, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_268_ok
  · have eq : Function.update (![16, 24, 16, 16] : IV) (2 : I) 24 = ![16, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_4_10_ok

def isoSub26_4_12 : GridTree := .split 1 24 isoLeaf26_269 isoSub26_4_11
theorem isoSub26_4_12_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 16] ![24, 32, 32, 32] isoSub26_4_12 := by
  change (![16, 16, 16, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 16] (Function.update ![24, 32, 32, 32] (1 : I) 24) isoLeaf26_269 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 16, 16] (1 : I) 24) ![24, 32, 32, 32] isoSub26_4_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (1 : I) 24 = ![24, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_269_ok
  · have eq : Function.update (![16, 16, 16, 16] : IV) (1 : I) 24 = ![16, 24, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_4_11_ok

end MathProofs.ConcaveCoverage.Box
