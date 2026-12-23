import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 36 0 12 = some ⟨-11788835664549032318344127247670631496,-1545311214419651086631336312686772⟩ := by decide +kernel
theorem chunk036_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 36 12 12 = some ⟨-48935050704379671055787630214288001391,-9349638563026489562107482923789348343⟩ := by decide +kernel
theorem chunk036_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 36 24 12 = some ⟨-68158634056700327432334405512634208983,-20708516992335449632697663490727425018⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk036_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 36 12 12 12 chunk036_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 36 0 12 24 chunk036_00 h01
  exact h00
theorem chunk037_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 37 0 12 = some ⟨-13668512636656023886293925475293717096,-781596711711071972773334560642882088⟩ := by decide +kernel
theorem chunk037_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 37 12 12 = some ⟨-56519172569523167920893579738844448421,-13832878131321034166816461851723763911⟩ := by decide +kernel
theorem chunk037_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 37 24 12 = some ⟨-78446120592595676417979795933513908220,-27874377890305177718219934814399734841⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk037_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 37 12 12 12 chunk037_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 37 0 12 24 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
