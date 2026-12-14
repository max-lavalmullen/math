import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk064_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 64 0 12 = some ⟨-4138195963785571661685291747280269001,17211643133370735242835362931542460311⟩ := by decide +kernel
theorem chunk064_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 64 12 12 = some ⟨7901162323755988354042177514571017230,17579762333611898717145087355631685908⟩ := by decide +kernel

theorem row064 : row 64 = some (R 64) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk064_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 64 0 12 12 chunk064_00 h01
  exact h00
theorem chunk065_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 65 0 12 = some ⟨-7306229699687282007633423900003647189,14524672240050891632374238642066611010⟩ := by decide +kernel
theorem chunk065_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 65 12 12 = some ⟨7047100939495958027883065854301768881,16548353531246976868988852606578783196⟩ := by decide +kernel

theorem row065 : row 65 = some (R 65) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk065_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 65 0 12 12 chunk065_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
