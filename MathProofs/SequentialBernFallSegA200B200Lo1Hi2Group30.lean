import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk060_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 60 0 12 = some ⟨-239080225862785674791887433554732246725,-193084811258709745824605943742135233833⟩ := by decide +kernel
theorem chunk060_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 60 12 12 = some ⟨-257803726616396519603082662216044102082,-210460707900230405751033276507933703693⟩ := by decide +kernel
theorem chunk060_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 60 24 12 = some ⟨-240141655967010228151968005132178727644,-198586945917992831142315943888661311983⟩ := by decide +kernel
theorem chunk060_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 60 36 12 = some ⟨-197002464972356300225271578001427390459,-163956309785989632665331751361209936839⟩ := by decide +kernel

theorem row060 : row 60 = some (R 60) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk060_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 60 24 12 12 chunk060_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 60 12 12 24 chunk060_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 60 0 12 36 chunk060_00 h01
  exact h00
theorem chunk061_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 61 0 12 = some ⟨-244995598843273084905893969882086914447,-197096791694354735755713325256256738066⟩ := by decide +kernel
theorem chunk061_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 61 12 12 = some ⟨-263748710800540916645954976936553319380,-216067298845871042455201817498511942347⟩ := by decide +kernel
theorem chunk061_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 61 24 12 = some ⟨-246856918204881679341148960302747637233,-203764546341212739255866287586350742661⟩ := by decide +kernel
theorem chunk061_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 61 36 12 = some ⟨-202617443900890485460352810176535887972,-168583319647051062728441976461782463841⟩ := by decide +kernel

theorem row061 : row 61 = some (R 61) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk061_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 61 24 12 12 chunk061_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 61 12 12 24 chunk061_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 61 0 12 36 chunk061_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
