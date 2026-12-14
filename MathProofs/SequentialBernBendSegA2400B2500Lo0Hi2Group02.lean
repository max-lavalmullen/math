import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 4 0 12 = some ⟨100454015140648741409428521344823752,311971240825605542290346957544702489⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 4 12 12 = some ⟨563884354788806857175208036292837067,1582843603565008929999950414474255537⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 4 24 12 = some ⟨849820599828545636721995819681139274,2535990417399356689268155049536407381⟩ := by decide +kernel
theorem chunk004_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 4 36 12 = some ⟨683849990655448880952831005676583094,2260713276444251777655816927339393967⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk004_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 4 24 12 12 chunk004_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 4 12 12 24 chunk004_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 4 0 12 36 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 5 0 12 = some ⟨179504675870233325732741682794974624,521929837729818123080556306542750890⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 5 12 12 = some ⟨994063625029430015312407054874671345,2595595629580087234529917613024784939⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 5 24 12 = some ⟨1442965063163667304496068630983465133,4043318976120319345965950803093377432⟩ := by decide +kernel
theorem chunk005_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 5 36 12 = some ⟨1099822274127187374825997974908691675,3467878518162001183221013707456405258⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk005_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 5 24 12 12 chunk005_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 5 12 12 24 chunk005_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 5 0 12 36 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
