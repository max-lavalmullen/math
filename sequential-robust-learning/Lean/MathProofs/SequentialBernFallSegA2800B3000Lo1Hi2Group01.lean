import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 2 0 12 = some ⟨11753321457746762908860757056135368,116474297077978193779522835526593429⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 2 12 12 = some ⟨11320026555810771718272112851326033,108411033250585678987867038592660448⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk002_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 2 0 12 12 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 3 0 12 = some ⟨48056608964163363825280720984280363,261729800222426894681533136248011816⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 3 12 12 = some ⟨44993938585884911092948406993511540,244041149651885344226030286032679598⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk003_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 3 0 12 12 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
