import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 40 0 12 = some ⟨-18143241171102151004642619127125020718,-994151908314323509714588700091670388⟩ := by decide +kernel
theorem chunk040_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 40 12 12 = some ⟨-51571773326065394473518604513078641322,-15035690039234535671627236007450897816⟩ := by decide +kernel
theorem chunk040_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 40 24 12 = some ⟨-35348891386852748582841935649188490090,-12672168634836603029537128461145067332⟩ := by decide +kernel
theorem chunk040_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 40 36 12 = some ⟨-5384859457417643602200102516996885156,2201330062150588732799736167162973707⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk040_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 40 24 12 12 chunk040_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 40 12 12 24 chunk040_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 40 0 12 36 chunk040_00 h01
  exact h00
theorem chunk041_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 41 0 12 = some ⟨-20078843569859860460057373217976088780,-2007376486422207383208640775621722011⟩ := by decide +kernel
theorem chunk041_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 41 12 12 = some ⟨-57507226737919620126832999845436780345,-18914687977183585202683822891784232659⟩ := by decide +kernel
theorem chunk041_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 41 24 12 = some ⟨-40103291135662391838816682038941657446,-16199927024968561994659485139918459238⟩ := by decide +kernel
theorem chunk041_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 41 36 12 = some ⟨-7484217450735919693390277393660298152,376981303638021110668336696037698983⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk041_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 41 24 12 12 chunk041_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 41 12 12 24 chunk041_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 41 0 12 36 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
