import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk070_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 70 0 12 = some ⟨-288076889515661487962030318328033402780,-228076225529285806175725439619179981052⟩ := by decide +kernel
theorem chunk070_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 70 12 12 = some ⟨-321462468154629011759852034774572865073,-259925734612620753199849089784066938090⟩ := by decide +kernel
theorem chunk070_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 70 24 12 = some ⟨-306175665563437839067200097140106741099,-251878652557466690411585579601052388174⟩ := by decide +kernel
theorem chunk070_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 70 36 12 = some ⟨-253201916761519133947445757868122921756,-210972995723186325673293893679687308190⟩ := by decide +kernel

theorem row070 : row 70 = some (R 70) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk070_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 70 24 12 12 chunk070_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 70 12 12 24 chunk070_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 70 0 12 36 chunk070_00 h01
  exact h00
theorem chunk071_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 71 0 12 = some ⟨-291303492902765574164948943058435416551,-229215570262153699467962901882094067991⟩ := by decide +kernel
theorem chunk071_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 71 12 12 = some ⟨-325848960190321125230771911595459367011,-263690963252033588659856325154270126532⟩ := by decide +kernel
theorem chunk071_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 71 24 12 = some ⟨-311988343710217949126689719614003539447,-255975640333912718984491135252426288295⟩ := by decide +kernel
theorem chunk071_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 71 36 12 = some ⟨-258545079661824915743920923177781948332,-215183954379794269841798349635926406355⟩ := by decide +kernel

theorem row071 : row 71 = some (R 71) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk071_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 71 24 12 12 chunk071_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 71 12 12 24 chunk071_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 71 0 12 36 chunk071_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
