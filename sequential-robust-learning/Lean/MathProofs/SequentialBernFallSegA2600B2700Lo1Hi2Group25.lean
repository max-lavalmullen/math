import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 50 0 12 = some ⟨24390377199919352067591098103946730857,46404163871252817623243531376674459662⟩ := by decide +kernel
theorem chunk050_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 50 12 12 = some ⟨16465826116734861705426934000082304386,29250661088561316583624628509706993051⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk050_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 50 0 12 12 chunk050_00 h01
  exact h00
theorem chunk051_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 51 0 12 = some ⟨23224684567431425156444646812542646327,45184879644372943537427965005265425410⟩ := by decide +kernel
theorem chunk051_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 51 12 12 = some ⟨16059292095590871904160664704821311914,28758741845857817431615941149267911238⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk051_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 51 0 12 12 chunk051_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
