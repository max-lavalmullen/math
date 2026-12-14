import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 24 0 12 = some ⟨1228358081853079747050220014649244892,2590476152348887028415175802854494577⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 24 12 12 = some ⟨8662584374515190662954867493082018114,14529104623651936837948393395693041623⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 24 24 12 = some ⟨19122219246845908959334800119902566278,30636837285185506878824891717677258293⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 24 36 12 = some ⟨26694488287959183078032278882440469548,42807041325821327665490065665576092376⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk024_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 24 24 12 12 chunk024_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 24 12 12 24 chunk024_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 24 0 12 36 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 25 0 12 = some ⟨1324926581379322089691129521603485701,2755412950091723053965166935498384361⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 25 12 12 = some ⟨9289206133766237509168708018966859054,15469181533060713115830138345542321647⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 25 24 12 = some ⟨20323514861919851572480935914068513593,32531710358642099929448422769572612573⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 25 36 12 = some ⟨28131468178625436590359958349030733450,44911774142175532603381668256739513258⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk025_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 25 24 12 12 chunk025_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 25 12 12 24 chunk025_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 25 0 12 36 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
