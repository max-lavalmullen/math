import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk092_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 92 0 12 = some ⟨-258254348406969950971392272989967136224,-177631128168889816872561233350444162124⟩ := by decide +kernel
theorem chunk092_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 92 12 12 = some ⟨-361943210500350338789163881857656514818,-267903054617437834920494968672824730365⟩ := by decide +kernel
theorem chunk092_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 92 24 12 = some ⟨-396449618217293210293244960301354651410,-311851536739050794242183353385409549573⟩ := by decide +kernel
theorem chunk092_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 92 36 12 = some ⟨-350957560984541708325716009339145513296,-286260354450240194740671812914447045791⟩ := by decide +kernel

theorem row092 : row 92 = some (R 92) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk092_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 92 24 12 12 chunk092_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 92 12 12 24 chunk092_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 92 0 12 36 chunk092_00 h01
  exact h00
theorem chunk093_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 93 0 12 = some ⟨-254854783269253520165799763710661718512,-166488194079179486474234641788144288134⟩ := by decide +kernel
theorem chunk093_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 93 12 12 = some ⟨-356463676314654437655075018913758277414,-264925566443698702509306120227200568757⟩ := by decide +kernel
theorem chunk093_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 93 24 12 = some ⟨-395863955674713567879215777780756238488,-310250337342914019778694567261252527231⟩ := by decide +kernel
theorem chunk093_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 93 36 12 = some ⟨-353256759471863775105343209220639563952,-287676873096000350340080749526757258778⟩ := by decide +kernel

theorem row093 : row 93 = some (R 93) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk093_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 93 24 12 12 chunk093_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 93 12 12 24 chunk093_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 93 0 12 36 chunk093_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
