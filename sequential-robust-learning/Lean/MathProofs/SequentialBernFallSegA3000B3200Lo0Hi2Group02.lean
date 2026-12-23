import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 0 12 = some ⟨30216514047087011529934996546320183,159896742335944237269307223040152493⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 12 12 = some ⟨222196231490458503134876619396586920,866022222156891308536289141377855716⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 24 12 = some ⟨444598873776707911930829641035482256,1675402419837512245238852750443027928⟩ := by decide +kernel
theorem chunk004_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 36 12 = some ⟨523718553517098842809641318057676619,2025022923015980623291618313797873133⟩ := by decide +kernel
theorem chunk004_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 48 12 = some ⟨436054452731566600829951657767252117,1764814777360310018269645473929978609⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk004_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 36 12 12 chunk004_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 24 12 24 chunk004_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 12 12 36 chunk004_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 0 12 48 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 0 12 = some ⟨62230852879011252709179592077624657,269385927158397007969417157918159825⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 12 12 = some ⟨444757003887612799778614337414355351,1440993545548465752237606098857873686⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 24 12 = some ⟨879353504518497302666808223384325012,2780537109500014431845980960158202334⟩ := by decide +kernel
theorem chunk005_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 36 12 = some ⟨1015886468160826957823501982211206705,3332828933289394259149159606208493875⟩ := by decide +kernel
theorem chunk005_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 48 12 = some ⟨833018396230566305361362306704443573,2878664484301629233012100035027280152⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk005_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 36 12 12 chunk005_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 24 12 24 chunk005_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 12 12 36 chunk005_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 0 12 48 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
