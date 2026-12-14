import MathProofs.SequentialNarrowScalarA1800B1890W47Midpoint
import MathProofs.SequentialCurvatureObsMassW51
import MathProofs.SequentialHalfWeightCurvatureW51

open Set
namespace MathProofs.SequentialRobustLearning.NarrowMixedHalfA1800B1890W51
open DyadicBox
open MathProofs.SequentialRobustLearning.NarrowScalarA1800B1890W47
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def E : ℕ := 3
def mixedBox (p : NarrowCurvTimeW47) : DyadicBox :=
  if p.1.val < E then curvatureHalfTimeBoxW51 9 p else stateBox p

def mixedPanelSum (j : Fin 9) : ℤ :=
  ∑ k : Fin 10,
    ((mixedBox (j,k,true)).lo + (mixedBox (j,k,false)).lo)

theorem sum_mixed_panels :
    (∑ p : NarrowCurvTimeW47, (mixedBox p).lo) = ∑ j : Fin 9, mixedPanelSum j := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rfl
end MathProofs.SequentialRobustLearning.NarrowMixedHalfA1800B1890W51
