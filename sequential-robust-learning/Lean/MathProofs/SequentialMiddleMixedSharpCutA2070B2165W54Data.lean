import MathProofs.SequentialMiddleScalarA2070B2165W48Midpoint
import MathProofs.SequentialCurvatureObsMassW51
import MathProofs.SequentialSharpWeightCurvatureW54

open Set
namespace MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2070B2165W54
open DyadicBox
open MathProofs.SequentialRobustLearning.MiddleScalarA2070B2165W48
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def E : ℕ := 128
def timeRowIndex (p : MiddleCurvTimeW48) : ℕ :=
  20*p.1.val + 2*p.2.1.val + (if p.2.2 then 1 else 0)
def mixedBox (p : MiddleCurvTimeW48) : DyadicBox :=
  if timeRowIndex p < E then curvatureSharpTimeBoxW54 11 p else stateBox p

def mixedPanelSum (j : Fin 11) : ℤ :=
  ∑ k : Fin 10,
    ((mixedBox (j,k,true)).lo + (mixedBox (j,k,false)).lo)

theorem sum_mixed_panels :
    (∑ p : MiddleCurvTimeW48, (mixedBox p).lo) = ∑ j : Fin 11, mixedPanelSum j := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rfl
end MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2070B2165W54
