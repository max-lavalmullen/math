import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk058_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 58 0 12 = some ⟨-10367640137033229500391285318697307567,-1663762864820125357288357013820860355⟩ := by decide +kernel
theorem chunk058_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 58 12 12 = some ⟨-50074798242040576367957922325556249811,-16865685643117386551545844854101994222⟩ := by decide +kernel
theorem chunk058_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 58 24 12 = some ⟨-90688885895715601838845731577104482280,-40066399980329628490965528205875075826⟩ := by decide +kernel
theorem chunk058_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 58 36 12 = some ⟨-102372721768146953048516211224529708123,-51814802192770722943084141495432405218⟩ := by decide +kernel

theorem row058 : row 58 = some (R 58) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk058_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 58 24 12 12 chunk058_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 58 12 12 24 chunk058_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 58 0 12 36 chunk058_00 h01
  exact h00
theorem chunk059_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 59 0 12 = some ⟨-11166003550564445811118153553883789129,-2021121148095378252436179445126299582⟩ := by decide +kernel
theorem chunk059_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 59 12 12 = some ⟨-53875250366898521067518079495008197054,-19164200264197220672540415223426251181⟩ := by decide +kernel
theorem chunk059_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 59 24 12 = some ⟨-97431251868138198840466613804224335475,-44751543710960959247542058626611902548⟩ := by decide +kernel
theorem chunk059_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 59 36 12 = some ⟨-110185750024825782435935329233885017045,-57425386197131379673335628758898110299⟩ := by decide +kernel

theorem row059 : row 59 = some (R 59) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk059_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 59 24 12 12 chunk059_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 59 12 12 24 chunk059_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 59 0 12 36 chunk059_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
