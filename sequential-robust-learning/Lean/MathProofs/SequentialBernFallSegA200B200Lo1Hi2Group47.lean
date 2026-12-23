import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk094_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 94 0 12 = some ⟨-244175010648646230252739588348804933026,-157489712388627365426219461078139659194⟩ := by decide +kernel
theorem chunk094_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 94 12 12 = some ⟨-355608973045263298862038817460900696786,-259994142757639209828340168722776258875⟩ := by decide +kernel
theorem chunk094_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 94 24 12 = some ⟨-395308148871792939461789611986086530050,-308404003582703533631551563767326472099⟩ := by decide +kernel
theorem chunk094_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 94 36 12 = some ⟨-356218672859470516387882697315347421297,-289036182292777590738529325093442541477⟩ := by decide +kernel

theorem row094 : row 94 = some (R 94) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk094_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 94 24 12 12 chunk094_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 94 12 12 24 chunk094_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 94 0 12 36 chunk094_00 h01
  exact h00
theorem chunk095_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 95 0 12 = some ⟨-236538701610330897913604289892195161767,-148443033996375131196012597587960187817⟩ := by decide +kernel
theorem chunk095_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 95 12 12 = some ⟨-351442337549717275023143706031869642394,-252562804225810714577957272975288110694⟩ := by decide +kernel
theorem chunk095_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 95 24 12 = some ⟨-395273517344582206627329929306042572863,-306856439673027613656898359149790274539⟩ := by decide +kernel
theorem chunk095_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 95 36 12 = some ⟨-358448632768216881222311553603287098428,-290178346527173369541829125679148226812⟩ := by decide +kernel

theorem row095 : row 95 = some (R 95) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk095_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 95 24 12 12 chunk095_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 95 12 12 24 chunk095_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 95 0 12 36 chunk095_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
