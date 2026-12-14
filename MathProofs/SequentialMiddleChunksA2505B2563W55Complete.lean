import MathProofs.SequentialMiddleChunksA2505B2563W55Kept
import MathProofs.SequentialMidpointOracleA2505B2563W46Checked
import MathProofs.SequentialOracleGridW44A2505Packed

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA2505B2563W46.MiddleChunksComplete
open MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55

theorem slab {a b w : ℝ}
    (ha : a ∈ Icc (2505/1000:ℝ) (2563/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000)) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 :=
  curvature_from_kept_chunks ha hb hw OracleGridW44.A2505.checked actual_midpoint_boxes all_kept_chunks

#print axioms slab
end MathProofs.SequentialRobustLearning.MidpointOracleA2505B2563W46.MiddleChunksComplete
