import MathProofs.SequentialLateChunksA2689B2700W55Kept
import MathProofs.SequentialMidpointOracleA2689B2700W46Checked
import MathProofs.SequentialOracleGridW44A2689Packed

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA2689B2700W46.LateChunksComplete
open MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55

theorem slab {a b w : ℝ}
    (ha : a ∈ Icc (2689/1000:ℝ) (2700/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000)) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 :=
  curvature_from_kept_chunks ha hb hw OracleGridW44.A2689.checked actual_midpoint_boxes all_kept_chunks

#print axioms slab
end MathProofs.SequentialRobustLearning.MidpointOracleA2689B2700W46.LateChunksComplete
