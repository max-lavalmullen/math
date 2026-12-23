import MathProofs.SequentialBernFallSegA200B200Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 26 0 12 = some ⟨-61309431256858179917404126521578805650,-46604729130367702750206778094692418867⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 26 12 12 = some ⟨-35044139403447219758862018433737555305,-26619911502750683176021691298643784767⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 26 24 12 = some ⟨-17147121604103280648014064861388911027,-13021371721616760855383619894809973422⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk026_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 26 12 12 12 chunk026_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 26 0 12 24 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 27 0 12 = some ⟨-66449862244379916752531708846870772119,-50677722829056498756688928655377374011⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 27 12 12 = some ⟨-37854212581162325745805488998226478866,-28918515650878232613980879347943077835⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 27 24 12 = some ⟨-18453757530128785693541550853203676978,-14099348068629341143273996071016478615⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk027_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 27 12 12 12 chunk027_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 27 0 12 24 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
