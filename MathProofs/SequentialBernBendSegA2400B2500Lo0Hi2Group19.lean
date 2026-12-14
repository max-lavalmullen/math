import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 38 0 12 = some ⟨-61572842061360856418236455053416679215,12405069638128488176595730639572048633⟩ := by decide +kernel
theorem chunk038_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 38 12 12 = some ⟨-164844081920663411020114928916433521161,-8943393065140926133074451596734136345⟩ := by decide +kernel
theorem chunk038_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 38 24 12 = some ⟨-137019893656180999825505494408722877548,-45461613222939901072999942275619536790⟩ := by decide +kernel
theorem chunk038_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 38 36 12 = some ⟨-65055515645054278932580866743537047377,-33555100268385322285759982118090114467⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk038_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 38 24 12 12 chunk038_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 38 12 12 24 chunk038_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 38 0 12 36 chunk038_00 h01
  exact h00
theorem chunk039_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 39 0 12 = some ⟨-57777600376604447982669015637999181585,20884991239323325287746904199717877261⟩ := by decide +kernel
theorem chunk039_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 39 12 12 = some ⟨-149650915873458574382149824581693282023,9837946148155956838746558376434385805⟩ := by decide +kernel
theorem chunk039_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 39 24 12 = some ⟨-130722406752447030161152199350634640522,-39058922630803804527016254105729973540⟩ := by decide +kernel
theorem chunk039_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 39 36 12 = some ⟨-66635829992752537578129224800717881387,-33668102911643451774330747406656394524⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk039_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 39 24 12 12 chunk039_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 39 12 12 24 chunk039_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 39 0 12 36 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
