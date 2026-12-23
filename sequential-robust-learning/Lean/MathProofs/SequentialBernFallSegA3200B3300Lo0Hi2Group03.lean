import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 6 0 12 = some ⟨195038712909105893646226947846383885,647839803201058987573315765131126449⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 6 12 12 = some ⟨1172768601234943649006396493029655082,3164614224636855795715857112761403780⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 6 24 12 = some ⟨1856034894914233493243455254545134308,5061341993051362854040603921681101348⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 6 36 12 = some ⟨1564041645443780171077855965894705039,4549862479704733591310043409868306652⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk006_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 6 24 12 12 chunk006_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 6 12 12 24 chunk006_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 6 0 12 36 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 7 0 12 = some ⟨309444003101732479988966345784214692,929927444325852153508796670015396159⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 7 12 12 = some ⟨1836486022650476684076615816601976932,4532859863229187745952655067862353944⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 7 24 12 = some ⟨2830680668730392604780290681762827398,7150907597335848945226062524810169128⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 7 36 12 = some ⟨2338437500434418716873517091454603128,6295780858516242751541953990097096977⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk007_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 7 24 12 12 chunk007_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 7 12 12 24 chunk007_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 7 0 12 36 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
