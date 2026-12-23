import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk092_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 92 0 12 = some ⟨-128126369648544671163499346227015206115,-63528877077401806478482089020582498390⟩ := by decide +kernel
theorem chunk092_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 92 12 12 = some ⟨-45313986736473370985964646360619867299,-21022905449378294726313996355201659354⟩ := by decide +kernel

theorem row092 : row 92 = some (R 92) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk092_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 92 0 12 12 chunk092_00 h01
  exact h00
theorem chunk093_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 93 0 12 = some ⟨-131972341636801564794714453614275612693,-65208951600459236973644763767950755632⟩ := by decide +kernel
theorem chunk093_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 93 12 12 = some ⟨-47504127943480478938208350179641490303,-22066395351214859425457684103593381968⟩ := by decide +kernel

theorem row093 : row 93 = some (R 93) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk093_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 93 0 12 12 chunk093_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
