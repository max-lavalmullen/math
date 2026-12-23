import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk062_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 62 0 12 = some ⟨-18135267419552295101650792629722440262,8513467383102559750784672358530216649⟩ := by decide +kernel
theorem chunk062_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 62 12 12 = some ⟨2612900893514414727880278632683686524,13564865916746841127884869301952681140⟩ := by decide +kernel

theorem row062 : row 62 = some (R 62) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk062_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 62 0 12 12 chunk062_00 h01
  exact h00
theorem chunk063_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 63 0 12 = some ⟨-21318291013076838840877290317706613111,5802400677858276564110066703292560936⟩ := by decide +kernel
theorem chunk063_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 63 12 12 = some ⟨1562841285717793544789741861368795988,12387609145453769057883108423750622530⟩ := by decide +kernel

theorem row063 : row 63 = some (R 63) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk063_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 63 0 12 12 chunk063_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
