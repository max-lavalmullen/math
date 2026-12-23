import MathProofs.SequentialMiddleScalarA1890B1974W48Midpoint
import MathProofs.SequentialCurvatureObsMassW51
import MathProofs.SequentialHalfWeightCurvatureW51

open Set
namespace MathProofs.SequentialRobustLearning.MiddleMixedHalfA1890B1974W51
open DyadicBox
open MathProofs.SequentialRobustLearning.MiddleScalarA1890B1974W48
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def E : ℕ := 6
def mixedBox (p : MiddleCurvTimeW48) : DyadicBox :=
  if p.1.val < E then curvatureHalfTimeBoxW51 11 p else stateBox p

def mixedPanelSum (j : Fin 11) : ℤ :=
  ∑ k : Fin 10,
    ((mixedBox (j,k,true)).lo + (mixedBox (j,k,false)).lo)

theorem sum_mixed_panels :
    (∑ p : MiddleCurvTimeW48, (mixedBox p).lo) = ∑ j : Fin 11, mixedPanelSum j := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rfl
end MathProofs.SequentialRobustLearning.MiddleMixedHalfA1890B1974W51
