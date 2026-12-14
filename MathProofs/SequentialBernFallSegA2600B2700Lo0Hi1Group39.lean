import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk078_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 78 0 12 = some ⟨-18420655497567375407306481969935680830,-6232931023175155843760310039947090790⟩ := by decide +kernel
theorem chunk078_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 78 12 12 = some ⟨-91394752298558696562167340934665426160,-44272033352377900691258777712768358373⟩ := by decide +kernel
theorem chunk078_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 78 24 12 = some ⟨-170033780081903713706597016637235471854,-96200129458557739505433492285334004488⟩ := by decide +kernel
theorem chunk078_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 78 36 12 = some ⟨-214795941460880203908699035991995972672,-130022196633404110634596995256809457827⟩ := by decide +kernel

theorem row078 : row 78 = some (R 78) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk078_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 78 24 12 12 chunk078_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 78 12 12 24 chunk078_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 78 0 12 36 chunk078_00 h01
  exact h00
theorem chunk079_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 79 0 12 = some ⟨-18362098756007680918444648747871816342,-6223018284323104519957358948609711867⟩ := by decide +kernel
theorem chunk079_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 79 12 12 = some ⟨-91062185867137297754524182093376986349,-44218436345436593116500642819838613151⟩ := by decide +kernel
theorem chunk079_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 79 24 12 = some ⟨-170132208863356784232066090982361442273,-96299839963877195821511547791170610755⟩ := by decide +kernel
theorem chunk079_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 79 36 12 = some ⟨-216823206860592083197268002824034655781,-131120093109412179254612515075799564747⟩ := by decide +kernel

theorem row079 : row 79 = some (R 79) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk079_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 79 24 12 12 chunk079_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 79 12 12 24 chunk079_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 79 0 12 36 chunk079_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
