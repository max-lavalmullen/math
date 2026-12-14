import MathProofs.SequentialBernFallSegA2700B2800Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 38 0 12 = some ⟨14732878220579659172251209119961158596,36537460730813015039592919129552922977⟩ := by decide +kernel
theorem chunk038_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 38 12 12 = some ⟨12892321171922423580728761825356545459,25423044469088131502291537778307292659⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk038_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 38 0 12 12 chunk038_00 h01
  exact h00
theorem chunk039_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 39 0 12 = some ⟨12089407796408295263438189671103938885,33651374916627052593951333619007331236⟩ := by decide +kernel
theorem chunk039_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 39 12 12 = some ⟨12053634323235908436596037534384542656,24274671219017767742856108963057280577⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk039_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 39 0 12 12 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
