import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk102_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 102 0 12 = some ⟨-160837844783160182907491386359360198995,-95227963428662744159000691850976459407⟩ := by decide +kernel
theorem chunk102_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 102 12 12 = some ⟨-55809033584274775726765515138776587150,-30755123987205829919288971752096925456⟩ := by decide +kernel

theorem row102 : row 102 = some (R 102) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk102_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 102 0 12 12 chunk102_00 h01
  exact h00
theorem chunk103_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 103 0 12 = some ⟨-165328325602621614637965784313406174574,-98036698397129958714585015318307398892⟩ := by decide +kernel
theorem chunk103_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 103 12 12 = some ⟨-58498674740383689828026910205663443289,-32305465476749228955417607926068877008⟩ := by decide +kernel

theorem row103 : row 103 = some (R 103) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk103_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 103 0 12 12 chunk103_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
