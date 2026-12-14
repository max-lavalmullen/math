import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 0 12 = some ⟨141440528166464815489246655374567782,332161240675300658324609689610839715⟩ := by decide +kernel
theorem chunk008_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 12 12 = some ⟨894717401170657400562257880160243829,1788707675574542979812676574004180295⟩ := by decide +kernel
theorem chunk008_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 24 12 = some ⟨1629059092251804304237482100320127248,3316171074454298795619623787443649931⟩ := by decide +kernel
theorem chunk008_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 36 12 = some ⟨1714561654706687251703856823615265622,3710904983094485857879755503672930229⟩ := by decide +kernel
theorem chunk008_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 48 12 = some ⟨1259623987537974375945455143285579275,2943446914236999969038487352909344111⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk008_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 36 12 12 chunk008_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 24 12 24 chunk008_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 12 12 36 chunk008_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 0 12 48 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 0 12 = some ⟨185889837202133077398512273055568840,442642661088821579805208450441624776⟩ := by decide +kernel
theorem chunk009_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 12 12 = some ⟨1174189014517256601505752087183303519,2344501965790567495036882881435594904⟩ := by decide +kernel
theorem chunk009_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 24 12 = some ⟨2091019906182303312995849786074584733,4269105959214576780371516542848592182⟩ := by decide +kernel
theorem chunk009_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 36 12 = some ⟨2130809309162981479845308717704347328,4667841850360458104724261960264567971⟩ := by decide +kernel
theorem chunk009_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 48 12 = some ⟨1509412435924510335045801976383038242,3602292111124442356007223790802249797⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk009_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 36 12 12 chunk009_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 24 12 24 chunk009_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 12 12 36 chunk009_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 0 12 48 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
