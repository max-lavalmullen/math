import MathProofs.SequentialBernFallSegA200B200Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk056_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 56 0 12 = some ⟨-230069767266684910167190809316537135858,-181760593103830058086309626197211401144⟩ := by decide +kernel
theorem chunk056_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 56 12 12 = some ⟨-123300694854103543461811760569560149909,-98757627086003476407815405047641751576⟩ := by decide +kernel
theorem chunk056_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 56 24 12 = some ⟨-55000718477024220085702724702844796422,-44225384505305135749541246974622553326⟩ := by decide +kernel

theorem row056 : row 56 = some (R 56) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk056_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 56 12 12 12 chunk056_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 56 0 12 24 chunk056_00 h01
  exact h00
theorem chunk057_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 57 0 12 = some ⟨-235217591290019386796470697472769897146,-185532747491433406079949381960441230523⟩ := by decide +kernel
theorem chunk057_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 57 12 12 = some ⟨-125879533277228874456126218211676972691,-100766418564090015692160660094967735188⟩ := by decide +kernel
theorem chunk057_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 57 24 12 = some ⟨-55983838863918464866028830092498858272,-44967281413363496089069004263666071436⟩ := by decide +kernel

theorem row057 : row 57 = some (R 57) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk057_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 57 12 12 12 chunk057_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 57 0 12 24 chunk057_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
