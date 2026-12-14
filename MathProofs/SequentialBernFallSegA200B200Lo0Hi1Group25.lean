import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 50 0 12 = some ⟨-16452744197880020385791898877452503798,-7209324661693539114353122582106504199⟩ := by decide +kernel
theorem chunk050_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 50 12 12 = some ⟨-92018574965408924490720347076754998628,-58625214321738774295496958463422251342⟩ := by decide +kernel
theorem chunk050_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 50 24 12 = some ⟨-202466887468361788191846411059669751383,-143912730800606755788293290973868216267⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk050_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 50 12 12 12 chunk050_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 50 0 12 24 chunk050_00 h01
  exact h00
theorem chunk051_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 51 0 12 = some ⟨-15447702464987856472801979455597182032,-7214538499212346533731991857730563043⟩ := by decide +kernel
theorem chunk051_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 51 12 12 = some ⟨-90398708290501068549647396025410957704,-59583910001493901618228185471902305960⟩ := by decide +kernel
theorem chunk051_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 51 24 12 = some ⟨-203749839962551064559251466201408277773,-147702595240315432649094176218449471905⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk051_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 51 12 12 12 chunk051_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 51 0 12 24 chunk051_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
