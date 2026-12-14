import MathProofs.SequentialMiddleChunksA2646B2671W55Kept
import MathProofs.SequentialMidpointOracleA2646B2671W46Checked
import MathProofs.SequentialOracleGridW44A2646Packed

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA2646B2671W46.MiddleChunksComplete
open MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55

theorem slab {a b w : ℝ}
    (ha : a ∈ Icc (2646/1000:ℝ) (2671/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000)) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 :=
  curvature_from_kept_chunks ha hb hw OracleGridW44.A2646.checked actual_midpoint_boxes all_kept_chunks

#print axioms slab
end MathProofs.SequentialRobustLearning.MidpointOracleA2646B2671W46.MiddleChunksComplete
