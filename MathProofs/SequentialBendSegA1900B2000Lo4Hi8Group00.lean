import MathProofs.SequentialBendSegA1900B2000Lo4Hi8Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BendSegA1900B2000Lo4Hi8
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 0 0 12 = some ⟨-23003175555420541141513122665984609,45041186635839505346356645874403348⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk000_00
  exact h00
theorem chunk001_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 1 0 12 = some ⟨-69164113161657325643473740640656382,114683874112295681310867136896949166⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk001_00
  exact h00

end MathProofs.SequentialRobustLearning.BendSegA1900B2000Lo4Hi8
