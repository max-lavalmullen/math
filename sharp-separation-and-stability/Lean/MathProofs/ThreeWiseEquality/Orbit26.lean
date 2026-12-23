import MathProofs.ThreeWiseEquality.R26Part00
import MathProofs.ThreeWiseEquality.R26Part01
import MathProofs.ThreeWiseEquality.R26Part02
import MathProofs.ThreeWiseEquality.R26Part03
import MathProofs.ThreeWiseEquality.R26Part04
import MathProofs.ThreeWiseEquality.R26Part05
import MathProofs.ThreeWiseEquality.R26Part06
import MathProofs.ThreeWiseEquality.R26Part07
import MathProofs.ThreeWiseEquality.R26Part08
import MathProofs.ThreeWiseEquality.R26Part09
import MathProofs.ThreeWiseEquality.R26Part10
import MathProofs.ThreeWiseEquality.R26Part11
import MathProofs.ThreeWiseEquality.R26Part12
import MathProofs.ThreeWiseEquality.R26Part13
import MathProofs.ThreeWiseEquality.R26Part14
import MathProofs.ThreeWiseEquality.R26Part15
import MathProofs.ThreeWiseEquality.R26Part16
import MathProofs.ThreeWiseEquality.R26Part17
import MathProofs.ThreeWiseEquality.R26Part18
import MathProofs.ThreeWiseEquality.R26Part19
import MathProofs.ThreeWiseEquality.R26Part20
import MathProofs.ThreeWiseEquality.R26Part21
import MathProofs.ThreeWiseEquality.R26Part22
import MathProofs.ThreeWiseEquality.R26Part23
import MathProofs.ThreeWiseEquality.R26Part24
import MathProofs.ThreeWiseEquality.R26Part25
import MathProofs.ThreeWiseEquality.R26Part26
import MathProofs.ThreeWiseEquality.R26Part27
import MathProofs.ThreeWiseEquality.R26Part28
import MathProofs.ThreeWiseEquality.R26Part29
import MathProofs.ThreeWiseEquality.R26Part30
import MathProofs.ThreeWiseEquality.R26Part31
import MathProofs.ThreeWiseEquality.R26Part32
import MathProofs.ThreeWiseEquality.R26Part33
import MathProofs.ThreeWiseEquality.R26Part34
import MathProofs.ThreeWiseEquality.R26Part35
import MathProofs.ThreeWiseEquality.R26Part36
import MathProofs.ThreeWiseEquality.R26Part37
import MathProofs.ThreeWiseEquality.R26Part38
import MathProofs.ThreeWiseEquality.R26Part39

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoJoin26_0 : GridTree := .split 1 24 isoSub26_5_24 isoSub26_6_24
theorem isoJoin26_0_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 32, 32, 32] isoJoin26_0 := by
  change (![24, 16, 16, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 16] (Function.update ![32, 32, 32, 32] (1 : I) 24) isoSub26_5_24 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 16] (1 : I) 24) ![32, 32, 32, 32] isoSub26_6_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (1 : I) 24 = ![32, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_24_ok
  · have eq : Function.update (![24, 16, 16, 16] : IV) (1 : I) 24 = ![24, 24, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_24_ok

def isoJoin26_1 : GridTree := .split 0 24 isoSub26_4_12 isoJoin26_0
theorem isoJoin26_1_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 16] ![32, 32, 32, 32] isoJoin26_1 := by
  change (![16, 16, 16, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 16] (Function.update ![32, 32, 32, 32] (0 : I) 24) isoSub26_4_12 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 16, 16] (0 : I) 24) ![32, 32, 32, 32] isoJoin26_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (0 : I) 24 = ![24, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_4_12_ok
  · have eq : Function.update (![16, 16, 16, 16] : IV) (0 : I) 24 = ![24, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_0_ok

def isoJoin26_2 : GridTree := .split 3 16 isoSub26_3_14 isoJoin26_1
theorem isoJoin26_2_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 0] ![32, 32, 32, 32] isoJoin26_2 := by
  change (![16, 16, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 0] (Function.update ![32, 32, 32, 32] (3 : I) 16) isoSub26_3_14 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 16, 0] (3 : I) 16) ![32, 32, 32, 32] isoJoin26_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (3 : I) 16 = ![32, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_3_14_ok
  · have eq : Function.update (![16, 16, 16, 0] : IV) (3 : I) 16 = ![16, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_1_ok

def isoJoin26_3 : GridTree := .split 2 16 isoSub26_2_16 isoJoin26_2
theorem isoJoin26_3_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 0] ![32, 32, 32, 32] isoJoin26_3 := by
  change (![16, 16, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 0] (Function.update ![32, 32, 32, 32] (2 : I) 16) isoSub26_2_16 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 0, 0] (2 : I) 16) ![32, 32, 32, 32] isoJoin26_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (2 : I) 16 = ![32, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_2_16_ok
  · have eq : Function.update (![16, 16, 0, 0] : IV) (2 : I) 16 = ![16, 16, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_2_ok

def isoJoin26_4 : GridTree := .split 1 16 isoSub26_1_18 isoJoin26_3
theorem isoJoin26_4_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 0] ![32, 32, 32, 32] isoJoin26_4 := by
  change (![16, 0, 0, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 0] (Function.update ![32, 32, 32, 32] (1 : I) 16) isoSub26_1_18 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 0, 0] (1 : I) 16) ![32, 32, 32, 32] isoJoin26_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (1 : I) 16 = ![32, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_18_ok
  · have eq : Function.update (![16, 0, 0, 0] : IV) (1 : I) 16 = ![16, 16, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_3_ok

def isoJoin26_5 : GridTree := .split 0 16 isoLeaf26_297 isoJoin26_4
theorem isoJoin26_5_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] isoJoin26_5 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 32] (0 : I) 16) isoLeaf26_297 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 16) ![32, 32, 32, 32] isoJoin26_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (0 : I) 16 = ![16, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_297_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 16 = ![16, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_4_ok

def isoJoin26_6 : GridTree := .split 0 24 isoSub26_10_14 isoSub26_11_12
theorem isoJoin26_6_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] ![32, 32, 32, 48] isoJoin26_6 := by
  change (![16, 16, 16, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] (Function.update ![32, 32, 32, 48] (0 : I) 24) isoSub26_10_14 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 16, 32] (0 : I) 24) ![32, 32, 32, 48] isoSub26_11_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 48] : IV) (0 : I) 24 = ![24, 32, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_10_14_ok
  · have eq : Function.update (![16, 16, 16, 32] : IV) (0 : I) 24 = ![24, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_11_12_ok

def isoJoin26_7 : GridTree := .split 3 48 isoJoin26_6 isoLeaf26_204
theorem isoJoin26_7_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] ![32, 32, 32, 64] isoJoin26_7 := by
  change (![16, 16, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 32] (Function.update ![32, 32, 32, 64] (3 : I) 48) isoJoin26_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 16, 32] (3 : I) 48) ![32, 32, 32, 64] isoLeaf26_204
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 48 = ![32, 32, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_6_ok
  · have eq : Function.update (![16, 16, 16, 32] : IV) (3 : I) 48 = ![16, 16, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_204_ok

def isoJoin26_8 : GridTree := .split 2 16 isoSub26_9_12 isoJoin26_7
theorem isoJoin26_8_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 32] ![32, 32, 32, 64] isoJoin26_8 := by
  change (![16, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 32] (Function.update ![32, 32, 32, 64] (2 : I) 16) isoSub26_9_12 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 0, 32] (2 : I) 16) ![32, 32, 32, 64] isoJoin26_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (2 : I) 16 = ![32, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_9_12_ok
  · have eq : Function.update (![16, 16, 0, 32] : IV) (2 : I) 16 = ![16, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_7_ok

def isoJoin26_9 : GridTree := .split 1 16 isoSub26_8_16 isoJoin26_8
theorem isoJoin26_9_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] isoJoin26_9 := by
  change (![16, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 32] (Function.update ![32, 32, 32, 64] (1 : I) 16) isoSub26_8_16 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 0, 32] (1 : I) 16) ![32, 32, 32, 64] isoJoin26_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (1 : I) 16 = ![32, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_8_16_ok
  · have eq : Function.update (![16, 0, 0, 32] : IV) (1 : I) 16 = ![16, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_8_ok

def isoJoin26_10 : GridTree := .split 0 16 isoLeaf26_236 isoJoin26_9
theorem isoJoin26_10_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] isoJoin26_10 := by
  change (![0, 0, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 32] (Function.update ![32, 32, 32, 64] (0 : I) 16) isoLeaf26_236 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 0, 32] (0 : I) 16) ![32, 32, 32, 64] isoJoin26_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (0 : I) 16 = ![16, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_236_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (0 : I) 16 = ![16, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_9_ok

def isoJoin26_11 : GridTree := .split 3 32 isoJoin26_5 isoJoin26_10
theorem isoJoin26_11_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 64] isoJoin26_11 := by
  change (![0, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) isoJoin26_5 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] isoJoin26_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_5_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_10_ok

def isoJoin26_12 : GridTree := .split 3 16 isoSub26_15_10 isoSub26_16_26
theorem isoJoin26_12_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 48, 32] isoJoin26_12 := by
  change (![16, 16, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 48, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 0] (Function.update ![32, 32, 48, 32] (3 : I) 16) isoSub26_15_10 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 0] (3 : I) 16) ![32, 32, 48, 32] isoSub26_16_26
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 32] : IV) (3 : I) 16 = ![32, 32, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_15_10_ok
  · have eq : Function.update (![16, 16, 32, 0] : IV) (3 : I) 16 = ![16, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_16_26_ok

def isoJoin26_13 : GridTree := .split 2 48 isoJoin26_12 isoLeaf26_174
theorem isoJoin26_13_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 64, 32] isoJoin26_13 := by
  change (![16, 16, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 0] (Function.update ![32, 32, 64, 32] (2 : I) 48) isoJoin26_12 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 0] (2 : I) 48) ![32, 32, 64, 32] isoLeaf26_174
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (2 : I) 48 = ![32, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_12_ok
  · have eq : Function.update (![16, 16, 32, 0] : IV) (2 : I) 48 = ![16, 16, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_174_ok

def isoJoin26_14 : GridTree := .split 1 16 isoSub26_14_14 isoJoin26_13
theorem isoJoin26_14_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] isoJoin26_14 := by
  change (![16, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 0] (Function.update ![32, 32, 64, 32] (1 : I) 16) isoSub26_14_14 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 32, 0] (1 : I) 16) ![32, 32, 64, 32] isoJoin26_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (1 : I) 16 = ![32, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_14_14_ok
  · have eq : Function.update (![16, 0, 32, 0] : IV) (1 : I) 16 = ![16, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_13_ok

def isoJoin26_15 : GridTree := .split 0 16 isoLeaf26_203 isoJoin26_14
theorem isoJoin26_15_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] isoJoin26_15 := by
  change (![0, 0, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 32] (0 : I) 16) isoLeaf26_203 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 32, 0] (0 : I) 16) ![32, 32, 64, 32] isoJoin26_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (0 : I) 16 = ![16, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_203_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (0 : I) 16 = ![16, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_14_ok

def isoJoin26_16 : GridTree := .split 0 16 isoSub26_18_6 isoSub26_19_26
theorem isoJoin26_16_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] isoJoin26_16 := by
  change (![0, 0, 32, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 32] (Function.update ![32, 32, 64, 64] (0 : I) 16) isoSub26_18_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 32, 32] (0 : I) 16) ![32, 32, 64, 64] isoSub26_19_26
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (0 : I) 16 = ![16, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_18_6_ok
  · have eq : Function.update (![0, 0, 32, 32] : IV) (0 : I) 16 = ![16, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_19_26_ok

def isoJoin26_17 : GridTree := .split 3 32 isoJoin26_15 isoJoin26_16
theorem isoJoin26_17_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 64] isoJoin26_17 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) isoJoin26_15 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] isoJoin26_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_15_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_16_ok

def isoJoin26_18 : GridTree := .split 2 32 isoJoin26_11 isoJoin26_17
theorem isoJoin26_18_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 64, 64] isoJoin26_18 := by
  change (![0, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) isoJoin26_11 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] isoJoin26_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_11_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_17_ok

def isoJoin26_19 : GridTree := .split 3 16 isoSub26_22_10 isoSub26_23_24
theorem isoJoin26_19_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 0] ![32, 48, 32, 32] isoJoin26_19 := by
  change (![16, 32, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 0] (Function.update ![32, 48, 32, 32] (3 : I) 16) isoSub26_22_10 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 0] (3 : I) 16) ![32, 48, 32, 32] isoSub26_23_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 32] : IV) (3 : I) 16 = ![32, 48, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_22_10_ok
  · have eq : Function.update (![16, 32, 16, 0] : IV) (3 : I) 16 = ![16, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_23_24_ok

def isoJoin26_20 : GridTree := .split 2 16 isoSub26_21_12 isoJoin26_19
theorem isoJoin26_20_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 48, 32, 32] isoJoin26_20 := by
  change (![16, 32, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 0] (Function.update ![32, 48, 32, 32] (2 : I) 16) isoSub26_21_12 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 0, 0] (2 : I) 16) ![32, 48, 32, 32] isoJoin26_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 32] : IV) (2 : I) 16 = ![32, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_21_12_ok
  · have eq : Function.update (![16, 32, 0, 0] : IV) (2 : I) 16 = ![16, 32, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_19_ok

def isoJoin26_21 : GridTree := .split 1 48 isoJoin26_20 isoLeaf26_128
theorem isoJoin26_21_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 64, 32, 32] isoJoin26_21 := by
  change (![16, 32, 0, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 0] (Function.update ![32, 64, 32, 32] (1 : I) 48) isoJoin26_20 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 0, 0] (1 : I) 48) ![32, 64, 32, 32] isoLeaf26_128
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 32] : IV) (1 : I) 48 = ![32, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_20_ok
  · have eq : Function.update (![16, 32, 0, 0] : IV) (1 : I) 48 = ![16, 48, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_128_ok

def isoJoin26_22 : GridTree := .split 0 16 isoLeaf26_155 isoJoin26_21
theorem isoJoin26_22_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] isoJoin26_22 := by
  change (![0, 32, 0, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 32] (0 : I) 16) isoLeaf26_155 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 0, 0] (0 : I) 16) ![32, 64, 32, 32] isoJoin26_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 32] : IV) (0 : I) 16 = ![16, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_155_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (0 : I) 16 = ![16, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_21_ok

def isoJoin26_23 : GridTree := .split 0 16 isoSub26_25_8 isoSub26_26_24
theorem isoJoin26_23_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] isoJoin26_23 := by
  change (![0, 32, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 32] (Function.update ![32, 64, 32, 64] (0 : I) 16) isoSub26_25_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 0, 32] (0 : I) 16) ![32, 64, 32, 64] isoSub26_26_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (0 : I) 16 = ![16, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_25_8_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (0 : I) 16 = ![16, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_26_24_ok

def isoJoin26_24 : GridTree := .split 3 32 isoJoin26_22 isoJoin26_23
theorem isoJoin26_24_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 64] isoJoin26_24 := by
  change (![0, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) isoJoin26_22 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] isoJoin26_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_22_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_23_ok

def isoJoin26_25 : GridTree := .split 0 16 isoSub26_27_6 isoSub26_28_24
theorem isoJoin26_25_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 32] isoJoin26_25 := by
  change (![0, 32, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 32] (0 : I) 16) isoSub26_27_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 0] (0 : I) 16) ![32, 64, 64, 32] isoSub26_28_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (0 : I) 16 = ![16, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_27_6_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (0 : I) 16 = ![16, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_28_24_ok

def isoJoin26_26 : GridTree := .split 3 32 isoJoin26_25 isoSub26_29_10
theorem isoJoin26_26_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] isoJoin26_26 := by
  change (![0, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 64] (3 : I) 32) isoJoin26_25 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 0] (3 : I) 32) ![32, 64, 64, 64] isoSub26_29_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (3 : I) 32 = ![32, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_25_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (3 : I) 32 = ![0, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_29_10_ok

def isoJoin26_27 : GridTree := .split 2 32 isoJoin26_24 isoJoin26_26
theorem isoJoin26_27_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 64, 64] isoJoin26_27 := by
  change (![0, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) isoJoin26_24 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] isoJoin26_26
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_24_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_26_ok

def isoJoin26_28 : GridTree := .split 1 32 isoJoin26_18 isoJoin26_27
theorem isoJoin26_28_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] isoJoin26_28 := by
  change (![0, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) isoJoin26_18 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] isoJoin26_27
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_18_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_27_ok

def isoJoin26_29 : GridTree := .split 2 16 isoSub26_30_4 isoSub26_31_24
theorem isoJoin26_29_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 16, 32, 32] isoJoin26_29 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![48, 16, 32, 32] (2 : I) 16) isoSub26_30_4 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 16) ![48, 16, 32, 32] isoSub26_31_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 32] : IV) (2 : I) 16 = ![48, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_30_4_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 16 = ![32, 0, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_24_ok

def isoJoin26_30 : GridTree := .split 3 16 isoSub26_33_20 isoSub26_34_14
theorem isoJoin26_30_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] ![48, 32, 32, 32] isoJoin26_30 := by
  change (![32, 16, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] (Function.update ![48, 32, 32, 32] (3 : I) 16) isoSub26_33_20 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 0] (3 : I) 16) ![48, 32, 32, 32] isoSub26_34_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 32] : IV) (3 : I) 16 = ![48, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_20_ok
  · have eq : Function.update (![32, 16, 16, 0] : IV) (3 : I) 16 = ![32, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_34_14_ok

def isoJoin26_31 : GridTree := .split 2 16 isoSub26_32_24 isoJoin26_30
theorem isoJoin26_31_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 0] ![48, 32, 32, 32] isoJoin26_31 := by
  change (![32, 16, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 0] (Function.update ![48, 32, 32, 32] (2 : I) 16) isoSub26_32_24 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 0] (2 : I) 16) ![48, 32, 32, 32] isoJoin26_30
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 32] : IV) (2 : I) 16 = ![48, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_24_ok
  · have eq : Function.update (![32, 16, 0, 0] : IV) (2 : I) 16 = ![32, 16, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_30_ok

def isoJoin26_32 : GridTree := .split 1 16 isoJoin26_29 isoJoin26_31
theorem isoJoin26_32_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 32, 32, 32] isoJoin26_32 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![48, 32, 32, 32] (1 : I) 16) isoJoin26_29 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 16) ![48, 32, 32, 32] isoJoin26_31
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 32] : IV) (1 : I) 16 = ![48, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_29_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 16 = ![32, 16, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_31_ok

def isoJoin26_33 : GridTree := .split 0 48 isoJoin26_32 isoLeaf26_38
theorem isoJoin26_33_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] isoJoin26_33 := by
  change (![32, 0, 0, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 32] (0 : I) 48) isoJoin26_32 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (0 : I) 48) ![64, 32, 32, 32] isoLeaf26_38
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 32] : IV) (0 : I) 48 = ![48, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_32_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (0 : I) 48 = ![48, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_38_ok

def isoJoin26_34 : GridTree := .split 3 32 isoJoin26_33 isoSub26_36_20
theorem isoJoin26_34_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] isoJoin26_34 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) isoJoin26_33 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] isoSub26_36_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_33_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_20_ok

def isoJoin26_35 : GridTree := .split 2 32 isoJoin26_34 isoSub26_37_22
theorem isoJoin26_35_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] isoJoin26_35 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) isoJoin26_34 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] isoSub26_37_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_34_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_37_22_ok

def isoJoin26_36 : GridTree := .split 2 32 isoSub26_38_26 isoLeaf26_0
theorem isoJoin26_36_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] isoJoin26_36 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) isoSub26_38_26 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] isoLeaf26_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_26_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_0_ok

def isoJoin26_37 : GridTree := .split 1 32 isoJoin26_35 isoJoin26_36
theorem isoJoin26_37_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] isoJoin26_37 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) isoJoin26_35 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] isoJoin26_36
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_35_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_36_ok

def isoJoin26_38 : GridTree := .split 0 32 isoJoin26_28 isoJoin26_37
theorem isoJoin26_38_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] isoJoin26_38 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) isoJoin26_28 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] isoJoin26_37
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_28_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin26_37_ok

def strictTree26 : GridTree := isoJoin26_38
theorem strictTree26_ok : tree7 strictRay26 (1 : ℤ) (fun _ => 0) (fun _ => 64) strictTree26 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact isoJoin26_38_ok
#print axioms strictTree26_ok

end MathProofs.ConcaveCoverage.Box
