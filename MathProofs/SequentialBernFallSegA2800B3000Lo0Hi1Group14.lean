import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 28 0 12 = some ⟨2466805924635049713763394158125327311,5368714727549681592063053527236010066⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 28 12 12 = some ⟨14272064996340492593393963097177553464,27323017150683532766322050441831373478⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 28 24 12 = some ⟨23852839100607596211432899280345215312,46512907768921418375181034539044356770⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk028_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 28 12 12 12 chunk028_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 28 0 12 24 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 29 0 12 = some ⟨2517814368872780886050272077560699484,5487958320518276959117788266173968836⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 29 12 12 = some ⟨14263420334549249733921750030179334358,27839776094818805262994366112026116033⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 29 24 12 = some ⟨23343461420464851972205684930291562268,46869162932214212890759267713253775564⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk029_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 29 12 12 12 chunk029_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 29 0 12 24 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
