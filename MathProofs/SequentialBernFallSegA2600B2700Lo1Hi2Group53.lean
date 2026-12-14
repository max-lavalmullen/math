import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk106_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 106 0 12 = some ⟨-177567295217426193885187311348648524476,-105316213021830786128570595230772469230⟩ := by decide +kernel
theorem chunk106_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 106 12 12 = some ⟨-65886051967844010588573607438910407546,-36589808942288507810886458222962959958⟩ := by decide +kernel

theorem row106 : row 106 = some (R 106) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk106_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 106 0 12 12 chunk106_00 h01
  exact h00
theorem chunk107_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 107 0 12 = some ⟨-181621526851637665935780846624557311277,-107680733812771017488841734957459762837⟩ := by decide +kernel
theorem chunk107_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 107 12 12 = some ⟨-68602154231937089814360007874921718851,-38150748915489138620896449744857058975⟩ := by decide +kernel

theorem row107 : row 107 = some (R 107) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk107_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 107 0 12 12 chunk107_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
