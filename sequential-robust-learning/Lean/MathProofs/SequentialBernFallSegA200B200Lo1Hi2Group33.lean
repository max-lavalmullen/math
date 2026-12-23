import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk066_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 66 0 12 = some ⟨-270985895860195540951377336521094420493,-216799650238725819924007563597643254467⟩ := by decide +kernel
theorem chunk066_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 66 12 12 = some ⟨-297796253269271367425233542741459054749,-241901975001261841379693004759699163997⟩ := by decide +kernel
theorem chunk066_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 66 24 12 = some ⟨-280697039548623111347738036111525747759,-231081120761229602173241207199133359013⟩ := by decide +kernel
theorem chunk066_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 66 36 12 = some ⟨-230979712657515922385315060216477777279,-192234007832513907123152018389000175690⟩ := by decide +kernel

theorem row066 : row 66 = some (R 66) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk066_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 66 24 12 12 chunk066_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 66 12 12 24 chunk066_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 66 0 12 36 chunk066_00 h01
  exact h00
theorem chunk067_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 67 0 12 = some ⟨-276242034322567361973652781492176661974,-219397337186523505251950807765477461648⟩ := by decide +kernel
theorem chunk067_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 67 12 12 = some ⟨-303819296853402326340437456517279926242,-246915320314087063550420407730720716343⟩ := by decide +kernel
theorem chunk067_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 67 24 12 = some ⟨-286739815409567995884707515262435819233,-236837863759599673258387813500080124251⟩ := by decide +kernel
theorem chunk067_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 67 36 12 = some ⟨-236600266381833127435030336149842553560,-197036081810637284054090066790794061138⟩ := by decide +kernel

theorem row067 : row 67 = some (R 67) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk067_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 67 24 12 12 chunk067_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 67 12 12 24 chunk067_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 67 0 12 36 chunk067_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
