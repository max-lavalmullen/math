import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 0 12 = some ⟨-18897598617527403413850776874666140920,-1493385027285575604117874049617161632⟩ := by decide +kernel
theorem chunk044_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 12 12 = some ⟨-67407549396968406108932520547866447288,-16771115874575145772407955516983954965⟩ := by decide +kernel
theorem chunk044_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 24 12 = some ⟨-71999581352764134322676849864768115102,-25310722197475732619809120764103164452⟩ := by decide +kernel
theorem chunk044_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 36 12 = some ⟨-37914443769597786215252768966238052209,-12810238612307348526892755827851104213⟩ := by decide +kernel
theorem chunk044_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 48 12 = some ⟨-8247408364710062237122808329436250624,1335877903298724933720015376257959253⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk044_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 36 12 12 chunk044_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 24 12 24 chunk044_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 12 12 36 chunk044_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 0 12 48 chunk044_00 h01
  exact h00
theorem chunk045_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 0 12 = some ⟨-20587383611030301169369791695450387629,-2060804210433414109824177728767116323⟩ := by decide +kernel
theorem chunk045_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 12 12 = some ⟨-73153390559153395599393153848566968194,-19913056522335993072460105871159398887⟩ := by decide +kernel
theorem chunk045_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 24 12 = some ⟨-78424056644435682190091232111467273133,-29484815759469769003519393015623670420⟩ := by decide +kernel
theorem chunk045_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 36 12 = some ⟨-42355430523550776574141410189635901507,-15796765311106863511234243772283652498⟩ := by decide +kernel
theorem chunk045_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 48 12 = some ⟨-10338107825370051969908597768274786761,-281051464689176544445856752510463933⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk045_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 36 12 12 chunk045_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 24 12 24 chunk045_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 12 12 36 chunk045_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 0 12 48 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
