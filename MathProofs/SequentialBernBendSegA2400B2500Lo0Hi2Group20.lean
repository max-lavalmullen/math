import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 40 0 12 = some ⟨-53484643769195164747513859827106525185,29960484275215605586885731460703524663⟩ := by decide +kernel
theorem chunk040_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 40 12 12 = some ⟨-131486761054004616771774790274651678116,32597365315379795727439897185425315194⟩ := by decide +kernel
theorem chunk040_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 40 24 12 = some ⟨-122914872906500865613895772610197534209,-31020907903824535766598434066925439743⟩ := by decide +kernel
theorem chunk040_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 40 36 12 = some ⟨-68190707368381968292930187803338493872,-33368508040290037775758459740204452038⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk040_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 40 24 12 12 chunk040_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 40 12 12 24 chunk040_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 40 0 12 36 chunk040_00 h01
  exact h00
theorem chunk041_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 41 0 12 = some ⟨-48377350486587218874738544842910981708,39376516133473918675114829818411726654⟩ := by decide +kernel
theorem chunk041_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 41 12 12 = some ⟨-110681030406847665716307804072483769687,58509349460848781741333560302814611051⟩ := by decide +kernel
theorem chunk041_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 41 24 12 = some ⟨-112973251607189778738711292614035965472,-21131124189465325378113195928392198118⟩ := by decide +kernel
theorem chunk041_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 41 36 12 = some ⟨-69456229308548405729952046964093859691,-32810955825326322193851453619154484788⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk041_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 41 24 12 12 chunk041_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 41 12 12 24 chunk041_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 41 0 12 36 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
