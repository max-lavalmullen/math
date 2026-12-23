import MathProofs.SequentialCurvatureSlabGlueW45
import MathProofs.SequentialNarrowMixedHalfA1800B1890W51Complete
import MathProofs.SequentialMiddleMixedHalfA1890B1974W51Complete
import MathProofs.SequentialMiddleMixedHalfA1974B2070W51Complete
import MathProofs.SequentialMiddleMixedSharpCutA2070B2165W54Complete
import MathProofs.SequentialMiddleMixedSharpCutA2165B2263W54Complete
import MathProofs.SequentialMiddleMixedSharpCutA2263B2353W54Complete
import MathProofs.SequentialMiddleChunksA2353B2435W55Complete
import MathProofs.SequentialMiddleChunksA2435B2505W55Complete
import MathProofs.SequentialMiddleChunksA2505B2563W55Complete
import MathProofs.SequentialMiddleChunksA2563B2610W55Complete
import MathProofs.SequentialMiddleChunksA2610B2646W55Complete
import MathProofs.SequentialMiddleChunksA2646B2671W55Complete
import MathProofs.SequentialLateChunksA2671B2689W55Complete
import MathProofs.SequentialLateChunksA2689B2700W55Complete

open Set
namespace MathProofs.SequentialRobustLearning.SequentialAdaptiveAppendixCurvatureFinalW58
noncomputable section
set_option maxHeartbeats 30000000
def knots (j : ℕ) : ℝ := ((#[1800,1890,1974,2070,2165,2263,2353,2435,2505,2563,2610,2646,2671,2689,2700] : Array ℕ)[j]?.getD 0 : ℝ)/1000

theorem slab_at (j : ℕ) (hj : j < 14) {a b w : ℝ}
    (ha : a ∈ Icc (knots j) (knots (j+1)))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000)) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 := by
  interval_cases j
  · exact MidpointOracleA1800B1890W46.NarrowMixedHalfComplete.slab ha hb hw
  · exact MidpointOracleA1890B1974W46.MiddleMixedHalfComplete.slab ha hb hw
  · exact MidpointOracleA1974B2070W46.MiddleMixedHalfComplete.slab ha hb hw
  · exact MidpointOracleA2070B2165W46.MiddleMixedSharpCutComplete.slab ha hb hw
  · exact MidpointOracleA2165B2263W46.MiddleMixedSharpCutComplete.slab ha hb hw
  · exact MidpointOracleA2263B2353W46.MiddleMixedSharpCutComplete.slab ha hb hw
  · exact MidpointOracleA2353B2435W46.MiddleChunksComplete.slab ha hb hw
  · exact MidpointOracleA2435B2505W46.MiddleChunksComplete.slab ha hb hw
  · exact MidpointOracleA2505B2563W46.MiddleChunksComplete.slab ha hb hw
  · exact MidpointOracleA2563B2610W46.MiddleChunksComplete.slab ha hb hw
  · exact MidpointOracleA2610B2646W46.MiddleChunksComplete.slab ha hb hw
  · exact MidpointOracleA2646B2671W46.MiddleChunksComplete.slab ha hb hw
  · exact MidpointOracleA2671B2689W46.LateChunksComplete.slab ha hb hw
  · exact MidpointOracleA2689B2700W46.LateChunksComplete.slab ha hb hw

theorem original_global_curvature :
    ∀ a ∈ Icc ((18:ℝ)/10) (27/10), ∀ b ∈ Icc (2211/1000:ℝ) (2212/1000),
      ∀ w ∈ Icc (47865/100000:ℝ) (47877/100000), integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 := by
  apply original_global_curvature_of_slabs_w45 (T:=knots) (n:=14) (by decide)
  · intro j hj
    interval_cases j <;> norm_num [knots]
  · norm_num [knots]
  · norm_num [knots]
  · intro j hj a ha b hb w hw
    exact slab_at j hj ha hb hw

#print axioms original_global_curvature
end
end MathProofs.SequentialRobustLearning.SequentialAdaptiveAppendixCurvatureFinalW58
