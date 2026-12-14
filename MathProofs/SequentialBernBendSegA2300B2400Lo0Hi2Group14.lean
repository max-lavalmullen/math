import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 28 0 12 = some ⟨-81203963513131610695945069217820824590,2366153160678787635305173447963321577⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 28 12 12 = some ⟨-227129714705565794191726035360885590408,-33175344658094585086045998143099884281⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 28 24 12 = some ⟨-175928655327849239517840538923969701639,-58345350560883245920145887495803709154⟩ := by decide +kernel
theorem chunk028_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 28 36 12 = some ⟨-72785036884232173179358057203147831069,-34107134329254465935377048198801208257⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk028_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 28 24 12 12 chunk028_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 28 12 12 24 chunk028_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 28 0 12 36 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 29 0 12 = some ⟨-77484017110609364049511153235616184332,12101329217734896935918222787070303591⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 29 12 12 = some ⟨-212987488317840125817703546547629236583,-15777286257076708765585554945963141271⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 29 24 12 = some ⟨-172013327017254758556511866897019801860,-52755503894665635920661677378866244988⟩ := by decide +kernel
theorem chunk029_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 29 36 12 = some ⟨-76282612212610282042564283897845466427,-35307563690057499289426600038295962302⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk029_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 29 24 12 12 chunk029_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 29 12 12 24 chunk029_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 29 0 12 36 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
