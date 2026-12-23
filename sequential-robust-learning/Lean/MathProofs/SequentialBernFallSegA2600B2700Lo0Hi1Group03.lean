import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 6 0 12 = some ⟨23253962357078292679567592816490021,103499612045137610880687733454963293⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 6 12 12 = some ⟨193499666047187376501991720541986949,581450218218979310085899669794736720⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 6 24 12 = some ⟨502337882897772989932243384771178935,1346090537112087298536515334513483312⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 6 36 12 = some ⟨800768159930149217305352994577445696,2133052010188879835236105855689303654⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk006_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 6 24 12 12 chunk006_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 6 12 12 24 chunk006_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 6 0 12 36 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 7 0 12 = some ⟨38425901766231250695227890683687033,146211744385557420743661656784247073⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 7 12 12 = some ⟨318028007419291083302219461697017381,850192392719515578903552169359314196⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 7 24 12 = some ⟨801220936367770413249483672038118995,1951912630924001302053405423110640362⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 7 36 12 = some ⟨1287564186703228921350390953346685664,3085442555411883042427491103648435225⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk007_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 7 24 12 12 chunk007_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 7 12 12 24 chunk007_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 7 0 12 36 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
