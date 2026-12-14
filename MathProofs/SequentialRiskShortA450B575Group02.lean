import MathProofs.SequentialRiskShortA450B575Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA450B575
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 4 0 8 = some ⟨0,28918182778114699648672431105550342495⟩ := by decide +kernel
theorem chunk004_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 4 8 8 = some ⟨538239213680399838851722613275845,2380707137954384217728162297444392000⟩ := by decide +kernel
theorem chunk004_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 4 16 8 = some ⟨794933275768031863306407198901,335274792318833952081728444357181⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h02 := chunk004_02
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 4 8 8 8 chunk004_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 4 0 8 16 chunk004_00 h01
  exact h00
theorem chunk005_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 5 0 8 = some ⟨0,33720967660940472506576301634118786764⟩ := by decide +kernel
theorem chunk005_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 5 8 8 = some ⟨363539733982361497057804080309435,2401989279853004635072248670432073168⟩ := by decide +kernel
theorem chunk005_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 5 16 8 = some ⟨627262250356599816538167738458,235896358966019300355089158162975⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h02 := chunk005_02
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 5 8 8 8 chunk005_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 5 0 8 16 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA450B575
