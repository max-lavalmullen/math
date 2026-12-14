import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk082_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 82 0 12 = some ⟨-302991262336198241821549190139157465843,-227918441958329715297293559081226261086⟩ := by decide +kernel
theorem chunk082_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 82 12 12 = some ⟨-367117977789410392906859704722149630674,-287999584104205414235099751507899063986⟩ := by decide +kernel
theorem chunk082_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 82 24 12 = some ⟨-368617658544165616562630410580982138849,-298233439871543833259050704628262772817⟩ := by decide +kernel
theorem chunk082_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 82 36 12 = some ⟨-313392439106963501446357672569027440998,-259151052931093097401859840026965243695⟩ := by decide +kernel

theorem row082 : row 82 = some (R 82) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk082_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 82 24 12 12 chunk082_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 82 12 12 24 chunk082_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 82 0 12 36 chunk082_00 h01
  exact h00
theorem chunk083_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 83 0 12 = some ⟨-302160848358860366299613009010692579622,-224460383625239988441399909003971415017⟩ := by decide +kernel
theorem chunk083_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 83 12 12 = some ⟨-369069055211709770080382459542279740373,-288981250469755779502917824070151585473⟩ := by decide +kernel
theorem chunk083_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 83 24 12 = some ⟨-372556378270089924764546677285714765368,-301351099914624328237338795927584872642⟩ := by decide +kernel
theorem chunk083_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 83 36 12 = some ⟨-317822597789632896595043064811189428273,-262536888371843514636169675509382405889⟩ := by decide +kernel

theorem row083 : row 83 = some (R 83) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk083_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 83 24 12 12 chunk083_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 83 12 12 24 chunk083_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 83 0 12 36 chunk083_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
