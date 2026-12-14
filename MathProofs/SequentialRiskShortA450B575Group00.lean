import MathProofs.SequentialRiskShortA450B575Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA450B575
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 0 0 8 = some ⟨0,973420564176617374388493743247263031⟩ := by decide +kernel
theorem chunk000_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 0 8 8 = some ⟨0,172700305773524272242520567674298830⟩ := by decide +kernel
theorem chunk000_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 0 16 8 = some ⟨0,108508954244232603060377926377072⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h02 := chunk000_02
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 0 8 8 8 chunk000_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 0 0 8 16 chunk000_00 h01
  exact h00
theorem chunk001_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 1 0 8 = some ⟨0,5342767437019604268701166245504299676⟩ := by decide +kernel
theorem chunk001_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 1 8 8 = some ⟨0,758768628369235017788227265198508493⟩ := by decide +kernel
theorem chunk001_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 1 16 8 = some ⟨0,333138358276127219924609407405160⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h02 := chunk001_02
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 1 8 8 8 chunk001_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 1 0 8 16 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA450B575
