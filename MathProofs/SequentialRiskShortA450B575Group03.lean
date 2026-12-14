import MathProofs.SequentialRiskShortA450B575Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA450B575
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 6 0 8 = some ⟨0,32234345705068470379846153970025352299⟩ := by decide +kernel
theorem chunk006_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 6 8 8 = some ⟨150583660732973780597841437963442,2204149640454827920166029521050297077⟩ := by decide +kernel
theorem chunk006_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 6 16 8 = some ⟨379018489261615026454072974328,163661203079103204433819448774055⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h02 := chunk006_02
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 6 8 8 8 chunk006_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 6 0 8 16 chunk006_00 h01
  exact h00
theorem chunk007_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 7 0 8 = some ⟨0,33425723529033876276264938137195210133⟩ := by decide +kernel
theorem chunk007_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 7 8 8 = some ⟨42295746653489834296486220984151,1959697055939517046290183917270967426⟩ := by decide +kernel
theorem chunk007_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 7 16 8 = some ⟨201115866519748067770630022967,102548611480274643392011990069515⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h02 := chunk007_02
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 7 8 8 8 chunk007_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 7 0 8 16 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA450B575
