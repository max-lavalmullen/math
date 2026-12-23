import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk088_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 88 0 12 = some ⟨-113752671907962335938782852604720689476,-55845511455252068460001996871758515401⟩ := by decide +kernel
theorem chunk088_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 88 12 12 = some ⟨-37478750528842370226062319724587853352,-16712906650548006876733977067520268415⟩ := by decide +kernel

theorem row088 : row 88 = some (R 88) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk088_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 88 0 12 12 chunk088_00 h01
  exact h00
theorem chunk089_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 89 0 12 = some ⟨-117430809472505265827792693849742328030,-57890654365236305066061649266267619273⟩ := by decide +kernel
theorem chunk089_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 89 12 12 = some ⟨-39444625520245477761684368565566125796,-17793995276739858423901420182459288321⟩ := by decide +kernel

theorem row089 : row 89 = some (R 89) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk089_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 89 0 12 12 chunk089_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
