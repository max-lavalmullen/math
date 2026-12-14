import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 26 0 12 = some ⟨-42507968913907207470898122274416593632,-5559558986394663377298628743434502454⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 26 12 12 = some ⟨-138461270972189299209597255573843786278,-39109271571412622661766306090839941220⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 26 24 12 = some ⟨-108414116186189531093436613249242494515,-43392592393023015494213886927404730858⟩ := by decide +kernel
theorem chunk026_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 26 36 12 = some ⟨-40565463214830282230473831758732080074,-16492905151050511160416914043996242488⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk026_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 26 24 12 12 chunk026_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 26 12 12 24 chunk026_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 26 0 12 36 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 27 0 12 = some ⟨-47345065326500982455639430648135725241,-6827646777609475853865140956123861263⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 27 12 12 = some ⟨-151308452850831946701112839403394135707,-43897862095523093914855758492942695836⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 27 24 12 = some ⟨-115839023421826156072817344536490859213,-47658210816782747787804831315584077514⟩ := by decide +kernel
theorem chunk027_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 27 36 12 = some ⟨-42863074097633751299642084204655891658,-18334671995895464409217138928074380102⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk027_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 27 24 12 12 chunk027_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 27 12 12 24 chunk027_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 27 0 12 36 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
