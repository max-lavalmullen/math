import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk074_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 74 0 12 = some ⟨-28612729355524405458097482261101782070,-6866314153087268427196845025655581668⟩ := by decide +kernel
theorem chunk074_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 74 12 12 = some ⟨-119040420054834602888381505107428293184,-44868270379355144658755760632513502447⟩ := by decide +kernel
theorem chunk074_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 74 24 12 = some ⟨-181556825830406567793301864286489506254,-82483211810616458787930213259383922464⟩ := by decide +kernel

theorem row074 : row 74 = some (R 74) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk074_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 74 12 12 12 chunk074_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 74 0 12 24 chunk074_00 h01
  exact h00
theorem chunk075_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 75 0 12 = some ⟨-28126968170566434565460193959018863455,-6788325161184644305868709803073971905⟩ := by decide +kernel
theorem chunk075_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 75 12 12 = some ⟨-117930162853503454455704935485107533821,-44352257694562799924570625421998453533⟩ := by decide +kernel
theorem chunk075_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 75 24 12 = some ⟨-182021141916917396082124591361038116837,-82037540031135199487883302885220334904⟩ := by decide +kernel

theorem row075 : row 75 = some (R 75) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk075_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 75 12 12 12 chunk075_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 75 0 12 24 chunk075_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
