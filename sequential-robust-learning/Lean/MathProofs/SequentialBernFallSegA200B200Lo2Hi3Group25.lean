import MathProofs.SequentialBernFallSegA200B200Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 50 0 12 = some ⟨-199034702047699738860415410227789014300,-157208971438223013668073751712686665493⟩ := by decide +kernel
theorem chunk050_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 50 12 12 = some ⟨-107269297836713967456506967869479345950,-85623202034672312363000502934498172844⟩ := by decide +kernel
theorem chunk050_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 50 24 12 = some ⟨-48618900763372680068925875453252065577,-38863282079883275872626822732611475554⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk050_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 50 12 12 12 chunk050_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 50 0 12 24 chunk050_00 h01
  exact h00
theorem chunk051_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 51 0 12 = some ⟨-204480358155462767628492259442824662335,-161822926730911387419012556596835304187⟩ := by decide +kernel
theorem chunk051_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 51 12 12 = some ⟨-109965489971307981599408477146301992292,-87944128347204184182512407808294711514⟩ := by decide +kernel
theorem chunk051_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 51 24 12 = some ⟨-49710003174727515071471111917557825732,-39796631705866394341002851857376860649⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk051_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 51 12 12 12 chunk051_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 51 0 12 24 chunk051_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
