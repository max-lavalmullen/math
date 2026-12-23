import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 10 0 12 = some ⟨-788900997297464743415925782296681772,4375458328389127184787202256666804152⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 10 12 12 = some ⟨-2899234264298584821864641771890507509,15038321702093934500364770926110704342⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 10 24 12 = some ⟨-7371390012758502550371767834504157449,15328221945469777302575001560462032646⟩ := by decide +kernel
theorem chunk010_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 10 36 12 = some ⟨-5578992382888616833753960923509625322,8334699254348542173461285727059520370⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk010_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 10 24 12 12 chunk010_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 10 12 12 24 chunk010_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 10 0 12 36 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 11 0 12 = some ⟨-2270073419487525079533160015952640271,4824363377121843266969369166614876238⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 11 12 12 = some ⟨-9295154804009132670783793108856072984,14673906367056776048156895748527701445⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 11 24 12 = some ⟨-15334799328111241044066316570519997949,12943448074638139154003598146978717923⟩ := by decide +kernel
theorem chunk011_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 11 36 12 = some ⟨-9598820861495628415924320963130959013,6395266076350345977572764733472541785⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk011_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 11 24 12 12 chunk011_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 11 12 12 24 chunk011_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 11 0 12 36 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
