import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk076_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 76 0 12 = some ⟨-27714618678622928989391451614485573452,-6721925927140480996303812981277867819⟩ := by decide +kernel
theorem chunk076_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 76 12 12 = some ⟨-116555960687985272312867543580255518231,-43693629446316746900886793823004756626⟩ := by decide +kernel
theorem chunk076_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 76 24 12 = some ⟨-181780439199279071891164422200851073190,-81589950188714623131401368034784526573⟩ := by decide +kernel

theorem row076 : row 76 = some (R 76) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk076_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 76 12 12 12 chunk076_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 76 0 12 24 chunk076_00 h01
  exact h00
theorem chunk077_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 77 0 12 = some ⟨-27271991592492078053676106256258026921,-6583237434455354425228031280552637762⟩ := by decide +kernel
theorem chunk077_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 77 12 12 = some ⟨-114918265267474571592679283760405512452,-42930529859053275288581990111509249385⟩ := by decide +kernel
theorem chunk077_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 77 24 12 = some ⟨-181303346547443308593620308297791818200,-80822547018293149366123750932468683580⟩ := by decide +kernel

theorem row077 : row 77 = some (R 77) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk077_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 77 12 12 12 chunk077_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 77 0 12 24 chunk077_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
