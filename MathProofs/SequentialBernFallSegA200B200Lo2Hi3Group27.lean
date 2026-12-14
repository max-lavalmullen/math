import MathProofs.SequentialBernFallSegA200B200Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 54 0 12 = some ⟨-220546614947978548552665916715501086328,-174076945407309409922107725625708734633⟩ := by decide +kernel
theorem chunk054_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 54 12 12 = some ⟨-118257023970291551331851195735186997601,-94538984273370189756182253521237307841⟩ := by decide +kernel
theorem chunk054_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 54 24 12 = some ⟨-52990002021315782349486649213338748304,-42513602948400486930632050543236131707⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk054_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 54 12 12 12 chunk054_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 54 0 12 24 chunk054_00 h01
  exact h00
theorem chunk055_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 55 0 12 = some ⟨-225469643319782047389554443777070092472,-177881328117554787243491095065568277117⟩ := by decide +kernel
theorem chunk055_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 55 12 12 = some ⟨-120773708521968827044326926892803240114,-96586492665449429197817360634822793023⟩ := by decide +kernel
theorem chunk055_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 55 24 12 = some ⟨-54005575305081412875962179469471492364,-43453971014960065037229369603483232843⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk055_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 55 12 12 12 chunk055_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 55 0 12 24 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
