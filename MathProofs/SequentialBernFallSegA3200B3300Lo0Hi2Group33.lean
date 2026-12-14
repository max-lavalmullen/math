import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk066_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 66 0 12 = some ⟨-28898344490836857307549948909524166145,-10562007818521007634144240043462086890⟩ := by decide +kernel
theorem chunk066_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 66 12 12 = some ⟨-99431327720139643885183279185545181451,-51289570147197926394308591904121965820⟩ := by decide +kernel
theorem chunk066_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 66 24 12 = some ⟨-115448490178681135004364546884767123054,-61485421574228403255885412255739673961⟩ := by decide +kernel
theorem chunk066_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 66 36 12 = some ⟨-61460840167459137012263088133502681538,-30932928844676378366492580548270526935⟩ := by decide +kernel

theorem row066 : row 66 = some (R 66) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk066_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 66 24 12 12 chunk066_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 66 12 12 24 chunk066_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 66 0 12 36 chunk066_00 h01
  exact h00
theorem chunk067_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 67 0 12 = some ⟨-27592861784128331279147208106087139239,-10122127866013220679580761391480615678⟩ := by decide +kernel
theorem chunk067_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 67 12 12 = some ⟨-96636221727234064146204273539142847431,-49642301275613548091516510985770926281⟩ := by decide +kernel
theorem chunk067_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 67 24 12 = some ⟨-115125343909305002315738525127050359336,-60917399410292887681616585576010933531⟩ := by decide +kernel
theorem chunk067_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 67 36 12 = some ⟨-62750224471997524660288368858155383006,-31412856118984320722663087554533968805⟩ := by decide +kernel

theorem row067 : row 67 = some (R 67) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk067_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 67 24 12 12 chunk067_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 67 12 12 24 chunk067_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 67 0 12 36 chunk067_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
