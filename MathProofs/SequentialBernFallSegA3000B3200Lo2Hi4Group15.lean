import MathProofs.SequentialBernFallSegA3000B3200Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 30 0 12 = some ⟨1013909933944273619216801329963781439,5610524264564027632960364402369438799⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 30 12 12 = some ⟨201031924265727931187746240296580875,733932593758587996200699185131131139⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk030_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 30 0 12 12 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 31 0 12 = some ⟨504428221460869831938220090041447392,4886461155415727910528700384752741736⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 31 12 12 = some ⟨185149076606864248439532756458717025,689281387490875829886702071083649118⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk031_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 31 0 12 12 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
