import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 2 0 12 = some ⟨-10944248353642872533757466898687456,-57605637139509050061150232343334⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 2 12 12 = some ⟨-62409264282358688462050975948243223,-7388453097721227986441495234863168⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 2 24 12 = some ⟨-119898747817613461290771621558716192,-20151876266755366419798448871461552⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk002_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 2 12 12 12 chunk002_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 2 0 12 24 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 3 0 12 = some ⟨-25444044254734450404618546577032983,-3225066107575803220547071516881703⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 3 12 12 = some ⟨-133947024279397916260018866685010101,-31519576755845073870632951342418134⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 3 24 12 = some ⟨-280114847223513367964942406595058806,-75158356667226197261788176803603302⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk003_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 3 12 12 12 chunk003_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 3 0 12 24 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
