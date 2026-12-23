import MathProofs.ThreeWiseSharp.R26Part00
import MathProofs.ThreeWiseSharp.R26Part01
import MathProofs.ThreeWiseSharp.R26Part02
import MathProofs.ThreeWiseSharp.R26Part03
import MathProofs.ThreeWiseSharp.R26Part04
import MathProofs.ThreeWiseSharp.R26Part05
import MathProofs.ThreeWiseSharp.R26Part06
import MathProofs.ThreeWiseSharp.R26Part07
import MathProofs.ThreeWiseSharp.R26Part08
import MathProofs.ThreeWiseSharp.R26Part09
import MathProofs.ThreeWiseSharp.R26Part10
import MathProofs.ThreeWiseSharp.R26Part11
import MathProofs.ThreeWiseSharp.R26Part12
import MathProofs.ThreeWiseSharp.R26Part13
import MathProofs.ThreeWiseSharp.R26Part14
import MathProofs.ThreeWiseSharp.R26Part15
import MathProofs.ThreeWiseSharp.R26Part16
import MathProofs.ThreeWiseSharp.R26Part17
import MathProofs.ThreeWiseSharp.R26Part18
import MathProofs.ThreeWiseSharp.R26Part19
import MathProofs.ThreeWiseSharp.R26Part20
import MathProofs.ThreeWiseSharp.R26Part21
import MathProofs.ThreeWiseSharp.R26Part22
import MathProofs.ThreeWiseSharp.R26Part23
import MathProofs.ThreeWiseSharp.R26Part24
import MathProofs.ThreeWiseSharp.R26Part25
import MathProofs.ThreeWiseSharp.R26Part26
import MathProofs.ThreeWiseSharp.R26Part27
import MathProofs.ThreeWiseSharp.R26Part28
import MathProofs.ThreeWiseSharp.R26Part29
import MathProofs.ThreeWiseSharp.R26Part30
import MathProofs.ThreeWiseSharp.R26Part31
import MathProofs.ThreeWiseSharp.R26Part32
import MathProofs.ThreeWiseSharp.R26Part33
import MathProofs.ThreeWiseSharp.R26Part34
import MathProofs.ThreeWiseSharp.R26Part35
import MathProofs.ThreeWiseSharp.R26Part36
import MathProofs.ThreeWiseSharp.R26Part37
import MathProofs.ThreeWiseSharp.R26Part38
import MathProofs.ThreeWiseSharp.R26Part39
import MathProofs.ThreeWiseSharp.R26Part40
import MathProofs.ThreeWiseSharp.R26Part41
import MathProofs.ThreeWiseSharp.R26Part42
import MathProofs.ThreeWiseSharp.R26Part43
import MathProofs.ThreeWiseSharp.R26Part44
import MathProofs.ThreeWiseSharp.R26Part45
import MathProofs.ThreeWiseSharp.R26Part46
import MathProofs.ThreeWiseSharp.R26Part47
import MathProofs.ThreeWiseSharp.R26Part48
import MathProofs.ThreeWiseSharp.R26Part49
import MathProofs.ThreeWiseSharp.R26Part50
import MathProofs.ThreeWiseSharp.R26Part51
import MathProofs.ThreeWiseSharp.R26Part52
import MathProofs.ThreeWiseSharp.R26Part53
import MathProofs.ThreeWiseSharp.R26Part54
import MathProofs.ThreeWiseSharp.R26Part55
import MathProofs.ThreeWiseSharp.R26Part56
import MathProofs.ThreeWiseSharp.R26Part57
import MathProofs.ThreeWiseSharp.R26Part58
import MathProofs.ThreeWiseSharp.R26Part59
import MathProofs.ThreeWiseSharp.R26Part60
import MathProofs.ThreeWiseSharp.R26Part61
import MathProofs.ThreeWiseSharp.R26Part62
import MathProofs.ThreeWiseSharp.R26Part63

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpJoin26_0 : GridTree := .split 0 28 sharpSub26_7_18 sharpSub26_8_8
theorem sharpJoin26_0_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 24] ![32, 24, 32, 32] sharpJoin26_0 := by
  change (![24, 16, 24, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 24] (Function.update ![32, 24, 32, 32] (0 : I) 28) sharpSub26_7_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 24] (0 : I) 28) ![32, 24, 32, 32] sharpSub26_8_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 32] : IV) (0 : I) 28 = ![28, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_18_ok
  · have eq : Function.update (![24, 16, 24, 24] : IV) (0 : I) 28 = ![28, 16, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_8_8_ok

def sharpJoin26_1 : GridTree := .split 3 24 sharpSub26_6_20 sharpJoin26_0
theorem sharpJoin26_1_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 16] ![32, 24, 32, 32] sharpJoin26_1 := by
  change (![24, 16, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 16] (Function.update ![32, 24, 32, 32] (3 : I) 24) sharpSub26_6_20 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 16] (3 : I) 24) ![32, 24, 32, 32] sharpJoin26_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 32] : IV) (3 : I) 24 = ![32, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_20_ok
  · have eq : Function.update (![24, 16, 24, 16] : IV) (3 : I) 24 = ![24, 16, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_0_ok

def sharpJoin26_2 : GridTree := .split 2 24 sharpSub26_5_22 sharpJoin26_1
theorem sharpJoin26_2_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 24, 32, 32] sharpJoin26_2 := by
  change (![24, 16, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 16] (Function.update ![32, 24, 32, 32] (2 : I) 24) sharpSub26_5_22 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 16] (2 : I) 24) ![32, 24, 32, 32] sharpJoin26_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 32] : IV) (2 : I) 24 = ![32, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_22_ok
  · have eq : Function.update (![24, 16, 16, 16] : IV) (2 : I) 24 = ![24, 16, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_1_ok

def sharpJoin26_3 : GridTree := .split 0 28 sharpSub26_10_18 sharpSub26_11_8
theorem sharpJoin26_3_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 24] ![32, 32, 24, 32] sharpJoin26_3 := by
  change (![24, 24, 16, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 24, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 24] (Function.update ![32, 32, 24, 32] (0 : I) 28) sharpSub26_10_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 24] (0 : I) 28) ![32, 32, 24, 32] sharpSub26_11_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 32] : IV) (0 : I) 28 = ![28, 32, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_18_ok
  · have eq : Function.update (![24, 24, 16, 24] : IV) (0 : I) 28 = ![28, 24, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_11_8_ok

def sharpJoin26_4 : GridTree := .split 3 24 sharpSub26_9_20 sharpJoin26_3
theorem sharpJoin26_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 16] ![32, 32, 24, 32] sharpJoin26_4 := by
  change (![24, 24, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 16] (Function.update ![32, 32, 24, 32] (3 : I) 24) sharpSub26_9_20 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 16] (3 : I) 24) ![32, 32, 24, 32] sharpJoin26_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 32] : IV) (3 : I) 24 = ![32, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_20_ok
  · have eq : Function.update (![24, 24, 16, 16] : IV) (3 : I) 24 = ![24, 24, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_3_ok

def sharpJoin26_5 : GridTree := .split 0 28 sharpSub26_12_18 sharpSub26_13_8
theorem sharpJoin26_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] ![32, 32, 32, 24] sharpJoin26_5 := by
  change (![24, 24, 24, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] (Function.update ![32, 32, 32, 24] (0 : I) 28) sharpSub26_12_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 16] (0 : I) 28) ![32, 32, 32, 24] sharpSub26_13_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 24] : IV) (0 : I) 28 = ![28, 32, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_18_ok
  · have eq : Function.update (![24, 24, 24, 16] : IV) (0 : I) 28 = ![28, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_13_8_ok

def sharpJoin26_6 : GridTree := .split 3 24 sharpJoin26_5 sharpSub26_14_10
theorem sharpJoin26_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] ![32, 32, 32, 32] sharpJoin26_6 := by
  change (![24, 24, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] (Function.update ![32, 32, 32, 32] (3 : I) 24) sharpJoin26_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 16] (3 : I) 24) ![32, 32, 32, 32] sharpSub26_14_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (3 : I) 24 = ![32, 32, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_5_ok
  · have eq : Function.update (![24, 24, 24, 16] : IV) (3 : I) 24 = ![24, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_14_10_ok

def sharpJoin26_7 : GridTree := .split 2 24 sharpJoin26_4 sharpJoin26_6
theorem sharpJoin26_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 16] ![32, 32, 32, 32] sharpJoin26_7 := by
  change (![24, 24, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 16] (Function.update ![32, 32, 32, 32] (2 : I) 24) sharpJoin26_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 16] (2 : I) 24) ![32, 32, 32, 32] sharpJoin26_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (2 : I) 24 = ![32, 32, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_4_ok
  · have eq : Function.update (![24, 24, 16, 16] : IV) (2 : I) 24 = ![24, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_6_ok

def sharpJoin26_8 : GridTree := .split 1 24 sharpJoin26_2 sharpJoin26_7
theorem sharpJoin26_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 32, 32, 32] sharpJoin26_8 := by
  change (![24, 16, 16, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 16] (Function.update ![32, 32, 32, 32] (1 : I) 24) sharpJoin26_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 16] (1 : I) 24) ![32, 32, 32, 32] sharpJoin26_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (1 : I) 24 = ![32, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_2_ok
  · have eq : Function.update (![24, 16, 16, 16] : IV) (1 : I) 24 = ![24, 24, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_7_ok

def sharpJoin26_9 : GridTree := .split 0 24 sharpSub26_4_18 sharpJoin26_8
theorem sharpJoin26_9_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 16] ![32, 32, 32, 32] sharpJoin26_9 := by
  change (![16, 16, 16, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 16] (Function.update ![32, 32, 32, 32] (0 : I) 24) sharpSub26_4_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 16] (0 : I) 24) ![32, 32, 32, 32] sharpJoin26_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (0 : I) 24 = ![24, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_18_ok
  · have eq : Function.update (![16, 16, 16, 16] : IV) (0 : I) 24 = ![24, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_8_ok

def sharpJoin26_10 : GridTree := .split 3 16 sharpSub26_3_24 sharpJoin26_9
theorem sharpJoin26_10_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 0] ![32, 32, 32, 32] sharpJoin26_10 := by
  change (![16, 16, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 0] (Function.update ![32, 32, 32, 32] (3 : I) 16) sharpSub26_3_24 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 0] (3 : I) 16) ![32, 32, 32, 32] sharpJoin26_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (3 : I) 16 = ![32, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_24_ok
  · have eq : Function.update (![16, 16, 16, 0] : IV) (3 : I) 16 = ![16, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_9_ok

def sharpJoin26_11 : GridTree := .split 2 16 sharpSub26_2_26 sharpJoin26_10
theorem sharpJoin26_11_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 0] ![32, 32, 32, 32] sharpJoin26_11 := by
  change (![16, 16, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 0] (Function.update ![32, 32, 32, 32] (2 : I) 16) sharpSub26_2_26 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 0, 0] (2 : I) 16) ![32, 32, 32, 32] sharpJoin26_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (2 : I) 16 = ![32, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_26_ok
  · have eq : Function.update (![16, 16, 0, 0] : IV) (2 : I) 16 = ![16, 16, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_10_ok

def sharpJoin26_12 : GridTree := .split 1 16 sharpSub26_1_26 sharpJoin26_11
theorem sharpJoin26_12_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 0] ![32, 32, 32, 32] sharpJoin26_12 := by
  change (![16, 0, 0, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 0] (Function.update ![32, 32, 32, 32] (1 : I) 16) sharpSub26_1_26 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 0, 0] (1 : I) 16) ![32, 32, 32, 32] sharpJoin26_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (1 : I) 16 = ![32, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_1_26_ok
  · have eq : Function.update (![16, 0, 0, 0] : IV) (1 : I) 16 = ![16, 16, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_11_ok

def sharpJoin26_13 : GridTree := .split 0 16 sharpLeaf26_461 sharpJoin26_12
theorem sharpJoin26_13_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] sharpJoin26_13 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 32] (0 : I) 16) sharpLeaf26_461 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 16) ![32, 32, 32, 32] sharpJoin26_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (0 : I) 16 = ![16, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_461_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 16 = ![16, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_12_ok

def sharpJoin26_14 : GridTree := .split 2 24 sharpSub26_19_16 sharpSub26_20_12
theorem sharpJoin26_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] ![32, 24, 32, 48] sharpJoin26_14 := by
  change (![24, 16, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 32, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![32, 24, 32, 48] (2 : I) 24) sharpSub26_19_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (2 : I) 24) ![32, 24, 32, 48] sharpSub26_20_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 48] : IV) (2 : I) 24 = ![32, 24, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_19_16_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (2 : I) 24 = ![24, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_20_12_ok

def sharpJoin26_15 : GridTree := .split 1 24 sharpJoin26_14 sharpSub26_21_14
theorem sharpJoin26_15_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] ![32, 32, 32, 48] sharpJoin26_15 := by
  change (![24, 16, 16, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![32, 32, 32, 48] (1 : I) 24) sharpJoin26_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (1 : I) 24) ![32, 32, 32, 48] sharpSub26_21_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 48] : IV) (1 : I) 24 = ![32, 24, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_14_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (1 : I) 24 = ![24, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_21_14_ok

def sharpJoin26_16 : GridTree := .split 0 24 sharpSub26_18_14 sharpJoin26_15
theorem sharpJoin26_16_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] ![32, 32, 32, 48] sharpJoin26_16 := by
  change (![16, 16, 16, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] (Function.update ![32, 32, 32, 48] (0 : I) 24) sharpSub26_18_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 32] (0 : I) 24) ![32, 32, 32, 48] sharpJoin26_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 48] : IV) (0 : I) 24 = ![24, 32, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_18_14_ok
  · have eq : Function.update (![16, 16, 16, 32] : IV) (0 : I) 24 = ![24, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_15_ok

def sharpJoin26_17 : GridTree := .split 3 48 sharpJoin26_16 sharpSub26_22_2
theorem sharpJoin26_17_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] ![32, 32, 32, 64] sharpJoin26_17 := by
  change (![16, 16, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] (Function.update ![32, 32, 32, 64] (3 : I) 48) sharpJoin26_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 32] (3 : I) 48) ![32, 32, 32, 64] sharpSub26_22_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 48 = ![32, 32, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_16_ok
  · have eq : Function.update (![16, 16, 16, 32] : IV) (3 : I) 48 = ![16, 16, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_22_2_ok

def sharpJoin26_18 : GridTree := .split 2 16 sharpSub26_17_18 sharpJoin26_17
theorem sharpJoin26_18_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 32] ![32, 32, 32, 64] sharpJoin26_18 := by
  change (![16, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 32] (Function.update ![32, 32, 32, 64] (2 : I) 16) sharpSub26_17_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 0, 32] (2 : I) 16) ![32, 32, 32, 64] sharpJoin26_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (2 : I) 16 = ![32, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_17_18_ok
  · have eq : Function.update (![16, 16, 0, 32] : IV) (2 : I) 16 = ![16, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_17_ok

def sharpJoin26_19 : GridTree := .split 1 16 sharpSub26_16_20 sharpJoin26_18
theorem sharpJoin26_19_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] sharpJoin26_19 := by
  change (![16, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 32] (Function.update ![32, 32, 32, 64] (1 : I) 16) sharpSub26_16_20 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 0, 32] (1 : I) 16) ![32, 32, 32, 64] sharpJoin26_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (1 : I) 16 = ![32, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_20_ok
  · have eq : Function.update (![16, 0, 0, 32] : IV) (1 : I) 16 = ![16, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_18_ok

def sharpJoin26_20 : GridTree := .split 0 16 sharpLeaf26_324 sharpJoin26_19
theorem sharpJoin26_20_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] sharpJoin26_20 := by
  change (![0, 0, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 32] (Function.update ![32, 32, 32, 64] (0 : I) 16) sharpLeaf26_324 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 0, 32] (0 : I) 16) ![32, 32, 32, 64] sharpJoin26_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (0 : I) 16 = ![16, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_324_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (0 : I) 16 = ![16, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_19_ok

def sharpJoin26_21 : GridTree := .split 3 32 sharpJoin26_13 sharpJoin26_20
theorem sharpJoin26_21_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 64] sharpJoin26_21 := by
  change (![0, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) sharpJoin26_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] sharpJoin26_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_13_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_20_ok

def sharpJoin26_22 : GridTree := .split 3 24 sharpSub26_27_16 sharpSub26_28_10
theorem sharpJoin26_22_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] ![32, 24, 40, 32] sharpJoin26_22 := by
  change (![24, 16, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 40, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![32, 24, 40, 32] (3 : I) 24) sharpSub26_27_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (3 : I) 24) ![32, 24, 40, 32] sharpSub26_28_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 40, 32] : IV) (3 : I) 24 = ![32, 24, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_27_16_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (3 : I) 24 = ![24, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_28_10_ok

def sharpJoin26_23 : GridTree := .split 2 40 sharpJoin26_22 sharpLeaf26_227
theorem sharpJoin26_23_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] ![32, 24, 48, 32] sharpJoin26_23 := by
  change (![24, 16, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 24, 48, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![32, 24, 48, 32] (2 : I) 40) sharpJoin26_22 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (2 : I) 40) ![32, 24, 48, 32] sharpLeaf26_227
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 48, 32] : IV) (2 : I) 40 = ![32, 24, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_22_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (2 : I) 40 = ![24, 16, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_227_ok

def sharpJoin26_24 : GridTree := .split 1 24 sharpJoin26_23 sharpSub26_30_14
theorem sharpJoin26_24_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] ![32, 32, 48, 32] sharpJoin26_24 := by
  change (![24, 16, 32, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 16] (Function.update ![32, 32, 48, 32] (1 : I) 24) sharpJoin26_23 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 16] (1 : I) 24) ![32, 32, 48, 32] sharpSub26_30_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 32] : IV) (1 : I) 24 = ![32, 24, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_23_ok
  · have eq : Function.update (![24, 16, 32, 16] : IV) (1 : I) 24 = ![24, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_30_14_ok

def sharpJoin26_25 : GridTree := .split 0 24 sharpSub26_26_12 sharpJoin26_24
theorem sharpJoin26_25_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 16] ![32, 32, 48, 32] sharpJoin26_25 := by
  change (![16, 16, 32, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 16] (Function.update ![32, 32, 48, 32] (0 : I) 24) sharpSub26_26_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 16] (0 : I) 24) ![32, 32, 48, 32] sharpJoin26_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 32] : IV) (0 : I) 24 = ![24, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_26_12_ok
  · have eq : Function.update (![16, 16, 32, 16] : IV) (0 : I) 24 = ![24, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_24_ok

def sharpJoin26_26 : GridTree := .split 3 16 sharpSub26_25_16 sharpJoin26_25
theorem sharpJoin26_26_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 48, 32] sharpJoin26_26 := by
  change (![16, 16, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 0] (Function.update ![32, 32, 48, 32] (3 : I) 16) sharpSub26_25_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 0] (3 : I) 16) ![32, 32, 48, 32] sharpJoin26_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 32] : IV) (3 : I) 16 = ![32, 32, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_25_16_ok
  · have eq : Function.update (![16, 16, 32, 0] : IV) (3 : I) 16 = ![16, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_25_ok

def sharpJoin26_27 : GridTree := .split 2 48 sharpJoin26_26 sharpSub26_31_4
theorem sharpJoin26_27_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 64, 32] sharpJoin26_27 := by
  change (![16, 16, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 0] (Function.update ![32, 32, 64, 32] (2 : I) 48) sharpJoin26_26 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 0] (2 : I) 48) ![32, 32, 64, 32] sharpSub26_31_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (2 : I) 48 = ![32, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_26_ok
  · have eq : Function.update (![16, 16, 32, 0] : IV) (2 : I) 48 = ![16, 16, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_31_4_ok

def sharpJoin26_28 : GridTree := .split 1 16 sharpSub26_24_16 sharpJoin26_27
theorem sharpJoin26_28_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] sharpJoin26_28 := by
  change (![16, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 0] (Function.update ![32, 32, 64, 32] (1 : I) 16) sharpSub26_24_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 0] (1 : I) 16) ![32, 32, 64, 32] sharpJoin26_27
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (1 : I) 16 = ![32, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_24_16_ok
  · have eq : Function.update (![16, 0, 32, 0] : IV) (1 : I) 16 = ![16, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_27_ok

def sharpJoin26_29 : GridTree := .split 0 16 sharpLeaf26_268 sharpJoin26_28
theorem sharpJoin26_29_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] sharpJoin26_29 := by
  change (![0, 0, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 32] (0 : I) 16) sharpLeaf26_268 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 32, 0] (0 : I) 16) ![32, 32, 64, 32] sharpJoin26_28
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (0 : I) 16 = ![16, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_268_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (0 : I) 16 = ![16, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_28_ok

def sharpJoin26_30 : GridTree := .split 1 16 sharpSub26_33_14 sharpSub26_34_14
theorem sharpJoin26_30_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] ![32, 32, 64, 64] sharpJoin26_30 := by
  change (![16, 0, 32, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 32, 64, 64] (1 : I) 16) sharpSub26_33_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 32, 32] (1 : I) 16) ![32, 32, 64, 64] sharpSub26_34_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (1 : I) 16 = ![32, 16, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_33_14_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (1 : I) 16 = ![16, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_34_14_ok

def sharpJoin26_31 : GridTree := .split 0 16 sharpSub26_32_8 sharpJoin26_30
theorem sharpJoin26_31_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] sharpJoin26_31 := by
  change (![0, 0, 32, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 32] (Function.update ![32, 32, 64, 64] (0 : I) 16) sharpSub26_32_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 32, 32] (0 : I) 16) ![32, 32, 64, 64] sharpJoin26_30
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (0 : I) 16 = ![16, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_32_8_ok
  · have eq : Function.update (![0, 0, 32, 32] : IV) (0 : I) 16 = ![16, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_30_ok

def sharpJoin26_32 : GridTree := .split 3 32 sharpJoin26_29 sharpJoin26_31
theorem sharpJoin26_32_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 64] sharpJoin26_32 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) sharpJoin26_29 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] sharpJoin26_31
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_29_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_31_ok

def sharpJoin26_33 : GridTree := .split 2 32 sharpJoin26_21 sharpJoin26_32
theorem sharpJoin26_33_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 64, 64] sharpJoin26_33 := by
  change (![0, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) sharpJoin26_21 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] sharpJoin26_32
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_21_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_32_ok

def sharpJoin26_34 : GridTree := .split 3 24 sharpSub26_39_18 sharpSub26_40_10
theorem sharpJoin26_34_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] ![32, 40, 24, 32] sharpJoin26_34 := by
  change (![24, 32, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![32, 40, 24, 32] (3 : I) 24) sharpSub26_39_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (3 : I) 24) ![32, 40, 24, 32] sharpSub26_40_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 24, 32] : IV) (3 : I) 24 = ![32, 40, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_39_18_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (3 : I) 24 = ![24, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_40_10_ok

def sharpJoin26_35 : GridTree := .split 2 24 sharpJoin26_34 sharpSub26_41_12
theorem sharpJoin26_35_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] ![32, 40, 32, 32] sharpJoin26_35 := by
  change (![24, 32, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![32, 40, 32, 32] (2 : I) 24) sharpJoin26_34 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (2 : I) 24) ![32, 40, 32, 32] sharpSub26_41_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 32] : IV) (2 : I) 24 = ![32, 40, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_34_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (2 : I) 24 = ![24, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_41_12_ok

def sharpJoin26_36 : GridTree := .split 1 40 sharpJoin26_35 sharpLeaf26_147
theorem sharpJoin26_36_ok : tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] ![32, 48, 32, 32] sharpJoin26_36 := by
  change (![24, 32, 16, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 32, 16, 16] (Function.update ![32, 48, 32, 32] (1 : I) 40) sharpJoin26_35 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 32, 16, 16] (1 : I) 40) ![32, 48, 32, 32] sharpLeaf26_147
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 32] : IV) (1 : I) 40 = ![32, 40, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_35_ok
  · have eq : Function.update (![24, 32, 16, 16] : IV) (1 : I) 40 = ![24, 40, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_147_ok

def sharpJoin26_37 : GridTree := .split 0 24 sharpSub26_38_12 sharpJoin26_36
theorem sharpJoin26_37_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 16] ![32, 48, 32, 32] sharpJoin26_37 := by
  change (![16, 32, 16, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 16] (Function.update ![32, 48, 32, 32] (0 : I) 24) sharpSub26_38_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 16] (0 : I) 24) ![32, 48, 32, 32] sharpJoin26_36
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 32] : IV) (0 : I) 24 = ![24, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_38_12_ok
  · have eq : Function.update (![16, 32, 16, 16] : IV) (0 : I) 24 = ![24, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_36_ok

def sharpJoin26_38 : GridTree := .split 3 16 sharpSub26_37_14 sharpJoin26_37
theorem sharpJoin26_38_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 0] ![32, 48, 32, 32] sharpJoin26_38 := by
  change (![16, 32, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 16, 0] (Function.update ![32, 48, 32, 32] (3 : I) 16) sharpSub26_37_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 16, 0] (3 : I) 16) ![32, 48, 32, 32] sharpJoin26_37
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 32] : IV) (3 : I) 16 = ![32, 48, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_37_14_ok
  · have eq : Function.update (![16, 32, 16, 0] : IV) (3 : I) 16 = ![16, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_37_ok

def sharpJoin26_39 : GridTree := .split 2 16 sharpSub26_36_14 sharpJoin26_38
theorem sharpJoin26_39_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 48, 32, 32] sharpJoin26_39 := by
  change (![16, 32, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 0] (Function.update ![32, 48, 32, 32] (2 : I) 16) sharpSub26_36_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 0] (2 : I) 16) ![32, 48, 32, 32] sharpJoin26_38
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 32] : IV) (2 : I) 16 = ![32, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_36_14_ok
  · have eq : Function.update (![16, 32, 0, 0] : IV) (2 : I) 16 = ![16, 32, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_38_ok

def sharpJoin26_40 : GridTree := .split 1 48 sharpJoin26_39 sharpSub26_43_6
theorem sharpJoin26_40_ok : tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 64, 32, 32] sharpJoin26_40 := by
  change (![16, 32, 0, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 32, 0, 0] (Function.update ![32, 64, 32, 32] (1 : I) 48) sharpJoin26_39 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 32, 0, 0] (1 : I) 48) ![32, 64, 32, 32] sharpSub26_43_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 32] : IV) (1 : I) 48 = ![32, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_39_ok
  · have eq : Function.update (![16, 32, 0, 0] : IV) (1 : I) 48 = ![16, 48, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_43_6_ok

def sharpJoin26_41 : GridTree := .split 0 16 sharpLeaf26_194 sharpJoin26_40
theorem sharpJoin26_41_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] sharpJoin26_41 := by
  change (![0, 32, 0, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 32] (0 : I) 16) sharpLeaf26_194 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 0, 0] (0 : I) 16) ![32, 64, 32, 32] sharpJoin26_40
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 32] : IV) (0 : I) 16 = ![16, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_194_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (0 : I) 16 = ![16, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_40_ok

def sharpJoin26_42 : GridTree := .split 0 16 sharpSub26_44_10 sharpSub26_45_26
theorem sharpJoin26_42_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] sharpJoin26_42 := by
  change (![0, 32, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 32] (Function.update ![32, 64, 32, 64] (0 : I) 16) sharpSub26_44_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 0, 32] (0 : I) 16) ![32, 64, 32, 64] sharpSub26_45_26
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (0 : I) 16 = ![16, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_44_10_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (0 : I) 16 = ![16, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_45_26_ok

def sharpJoin26_43 : GridTree := .split 3 32 sharpJoin26_41 sharpJoin26_42
theorem sharpJoin26_43_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 64] sharpJoin26_43 := by
  change (![0, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) sharpJoin26_41 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] sharpJoin26_42
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_41_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_42_ok

def sharpJoin26_44 : GridTree := .split 0 16 sharpSub26_46_6 sharpSub26_47_26
theorem sharpJoin26_44_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 32] sharpJoin26_44 := by
  change (![0, 32, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 32] (0 : I) 16) sharpSub26_46_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 0] (0 : I) 16) ![32, 64, 64, 32] sharpSub26_47_26
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (0 : I) 16 = ![16, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_46_6_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (0 : I) 16 = ![16, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_47_26_ok

def sharpJoin26_45 : GridTree := .split 3 32 sharpJoin26_44 sharpSub26_48_10
theorem sharpJoin26_45_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] sharpJoin26_45 := by
  change (![0, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 64] (3 : I) 32) sharpJoin26_44 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 32, 0] (3 : I) 32) ![32, 64, 64, 64] sharpSub26_48_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (3 : I) 32 = ![32, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_44_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (3 : I) 32 = ![0, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_48_10_ok

def sharpJoin26_46 : GridTree := .split 2 32 sharpJoin26_43 sharpJoin26_45
theorem sharpJoin26_46_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 64, 64] sharpJoin26_46 := by
  change (![0, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) sharpJoin26_43 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] sharpJoin26_45
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_43_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_45_ok

def sharpJoin26_47 : GridTree := .split 1 32 sharpJoin26_33 sharpJoin26_46
theorem sharpJoin26_47_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] sharpJoin26_47 := by
  change (![0, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) sharpJoin26_33 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] sharpJoin26_46
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_33_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_46_ok

def sharpJoin26_48 : GridTree := .split 0 40 sharpSub26_51_26 sharpLeaf26_79
theorem sharpJoin26_48_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 16] ![48, 16, 32, 32] sharpJoin26_48 := by
  change (![32, 0, 16, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 16] (Function.update ![48, 16, 32, 32] (0 : I) 40) sharpSub26_51_26 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 16, 16] (0 : I) 40) ![48, 16, 32, 32] sharpLeaf26_79
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 32] : IV) (0 : I) 40 = ![40, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_26_ok
  · have eq : Function.update (![32, 0, 16, 16] : IV) (0 : I) 40 = ![40, 0, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_79_ok

def sharpJoin26_49 : GridTree := .split 3 16 sharpSub26_50_2 sharpJoin26_48
theorem sharpJoin26_49_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 0] ![48, 16, 32, 32] sharpJoin26_49 := by
  change (![32, 0, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 0] (Function.update ![48, 16, 32, 32] (3 : I) 16) sharpSub26_50_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 16, 0] (3 : I) 16) ![48, 16, 32, 32] sharpJoin26_48
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 32] : IV) (3 : I) 16 = ![48, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_50_2_ok
  · have eq : Function.update (![32, 0, 16, 0] : IV) (3 : I) 16 = ![32, 0, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_48_ok

def sharpJoin26_50 : GridTree := .split 2 16 sharpSub26_49_4 sharpJoin26_49
theorem sharpJoin26_50_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 16, 32, 32] sharpJoin26_50 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![48, 16, 32, 32] (2 : I) 16) sharpSub26_49_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 16) ![48, 16, 32, 32] sharpJoin26_49
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 32] : IV) (2 : I) 16 = ![48, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_49_4_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 16 = ![32, 0, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_49_ok

def sharpJoin26_51 : GridTree := .split 0 40 sharpSub26_54_26 sharpLeaf26_62
theorem sharpJoin26_51_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 16] ![48, 32, 16, 32] sharpJoin26_51 := by
  change (![32, 16, 0, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 16] (Function.update ![48, 32, 16, 32] (0 : I) 40) sharpSub26_54_26 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 16] (0 : I) 40) ![48, 32, 16, 32] sharpLeaf26_62
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 32] : IV) (0 : I) 40 = ![40, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_26_ok
  · have eq : Function.update (![32, 16, 0, 16] : IV) (0 : I) 40 = ![40, 16, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_62_ok

def sharpJoin26_52 : GridTree := .split 3 16 sharpSub26_53_2 sharpJoin26_51
theorem sharpJoin26_52_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 0] ![48, 32, 16, 32] sharpJoin26_52 := by
  change (![32, 16, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 0] (Function.update ![48, 32, 16, 32] (3 : I) 16) sharpSub26_53_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 0] (3 : I) 16) ![48, 32, 16, 32] sharpJoin26_51
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 32] : IV) (3 : I) 16 = ![48, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_53_2_ok
  · have eq : Function.update (![32, 16, 0, 0] : IV) (3 : I) 16 = ![32, 16, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_51_ok

def sharpJoin26_53 : GridTree := .split 0 40 sharpSub26_56_26 sharpLeaf26_47
theorem sharpJoin26_53_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] ![48, 32, 32, 16] sharpJoin26_53 := by
  change (![32, 16, 16, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] (Function.update ![48, 32, 32, 16] (0 : I) 40) sharpSub26_56_26 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 0] (0 : I) 40) ![48, 32, 32, 16] sharpLeaf26_47
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 16] : IV) (0 : I) 40 = ![40, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_26_ok
  · have eq : Function.update (![32, 16, 16, 0] : IV) (0 : I) 40 = ![40, 16, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_47_ok

def sharpJoin26_54 : GridTree := .split 3 16 sharpJoin26_53 sharpSub26_58_14
theorem sharpJoin26_54_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] ![48, 32, 32, 32] sharpJoin26_54 := by
  change (![32, 16, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] (Function.update ![48, 32, 32, 32] (3 : I) 16) sharpJoin26_53 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 0] (3 : I) 16) ![48, 32, 32, 32] sharpSub26_58_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 32] : IV) (3 : I) 16 = ![48, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_53_ok
  · have eq : Function.update (![32, 16, 16, 0] : IV) (3 : I) 16 = ![32, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_58_14_ok

def sharpJoin26_55 : GridTree := .split 2 16 sharpJoin26_52 sharpJoin26_54
theorem sharpJoin26_55_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 0] ![48, 32, 32, 32] sharpJoin26_55 := by
  change (![32, 16, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 0] (Function.update ![48, 32, 32, 32] (2 : I) 16) sharpJoin26_52 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 0] (2 : I) 16) ![48, 32, 32, 32] sharpJoin26_54
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 32] : IV) (2 : I) 16 = ![48, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_52_ok
  · have eq : Function.update (![32, 16, 0, 0] : IV) (2 : I) 16 = ![32, 16, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_54_ok

def sharpJoin26_56 : GridTree := .split 1 16 sharpJoin26_50 sharpJoin26_55
theorem sharpJoin26_56_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 32, 32, 32] sharpJoin26_56 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![48, 32, 32, 32] (1 : I) 16) sharpJoin26_50 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 16) ![48, 32, 32, 32] sharpJoin26_55
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 32] : IV) (1 : I) 16 = ![48, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_50_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 16 = ![32, 16, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_55_ok

def sharpJoin26_57 : GridTree := .split 0 48 sharpJoin26_56 sharpLeaf26_38
theorem sharpJoin26_57_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] sharpJoin26_57 := by
  change (![32, 0, 0, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 32] (0 : I) 48) sharpJoin26_56 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (0 : I) 48) ![64, 32, 32, 32] sharpLeaf26_38
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 32] : IV) (0 : I) 48 = ![48, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_56_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (0 : I) 48 = ![48, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_38_ok

def sharpJoin26_58 : GridTree := .split 3 32 sharpJoin26_57 sharpSub26_60_20
theorem sharpJoin26_58_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] sharpJoin26_58 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) sharpJoin26_57 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] sharpSub26_60_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_57_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_60_20_ok

def sharpJoin26_59 : GridTree := .split 2 32 sharpJoin26_58 sharpSub26_61_22
theorem sharpJoin26_59_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] sharpJoin26_59 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) sharpJoin26_58 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] sharpSub26_61_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_58_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_22_ok

def sharpJoin26_60 : GridTree := .split 2 32 sharpSub26_62_26 sharpLeaf26_0
theorem sharpJoin26_60_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] sharpJoin26_60 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) sharpSub26_62_26 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] sharpLeaf26_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_26_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_0_ok

def sharpJoin26_61 : GridTree := .split 1 32 sharpJoin26_59 sharpJoin26_60
theorem sharpJoin26_61_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] sharpJoin26_61 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) sharpJoin26_59 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] sharpJoin26_60
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_59_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_60_ok

def sharpJoin26_62 : GridTree := .split 0 32 sharpJoin26_47 sharpJoin26_61
theorem sharpJoin26_62_ok : tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] sharpJoin26_62 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) sharpJoin26_47 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] sharpJoin26_61
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_47_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin26_61_ok

def sharpTree26 : GridTree := sharpJoin26_62
theorem sharpTree26_ok : tree19 sharpRay26 (1 : ℤ) (fun _ => 0) (fun _ => 64) sharpTree26 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact sharpJoin26_62_ok
#print axioms sharpTree26_ok

end MathProofs.ConcaveCoverage.Box
