import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk108_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 108 0 12 = some ⟨-185552658666473895594458357778298178734,-109776007859523944199500487075178101169⟩ := by decide +kernel
theorem chunk108_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 108 12 12 = some ⟨-71253129786859878957062790785540239165,-39476997830504030640648973285655373791⟩ := by decide +kernel

theorem row108 : row 108 = some (R 108) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk108_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 108 0 12 12 chunk108_00 h01
  exact h00
theorem chunk109_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 109 0 12 = some ⟨-189490990786228062664378229310269385276,-111898442653587987858169612692967498127⟩ := by decide +kernel
theorem chunk109_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 109 12 12 = some ⟨-73942576280096566353458636974219996391,-40984775682450673645380254421174043715⟩ := by decide +kernel

theorem row109 : row 109 = some (R 109) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk109_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 109 0 12 12 chunk109_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
