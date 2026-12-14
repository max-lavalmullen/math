import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk070_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 70 0 12 = some ⟨-24065317054313772380613629746415312450,310778242603592933749641662831146574⟩ := by decide +kernel
theorem chunk070_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 70 12 12 = some ⟨2076322315740655309669609390435675552,10814685677446534568928086891982616768⟩ := by decide +kernel

theorem row070 : row 70 = some (R 70) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk070_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 70 0 12 12 chunk070_00 h01
  exact h00
theorem chunk071_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 71 0 12 = some ⟨-27617309091542414019203965037275693400,-2544561995603342798172629703805715252⟩ := by decide +kernel
theorem chunk071_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 71 12 12 = some ⟨945096321892035749038465865548530490,9591904707972978488502309467398710514⟩ := by decide +kernel

theorem row071 : row 71 = some (R 71) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk071_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 71 0 12 12 chunk071_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
