import MathProofs.SequentialRiskShortA775B925Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA775B925
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 0 8 = some ⟨0,2524841493530363307595415959683307204⟩ := by decide +kernel
theorem chunk002_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 8 8 = some ⟨0,2244300524235836385019018893188496115⟩ := by decide +kernel
theorem chunk002_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 16 8 = some ⟨0,169709961884964580676391420130708086⟩ := by decide +kernel
theorem chunk002_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 24 8 = some ⟨0,1432654741150233829652528679216813⟩ := by decide +kernel
theorem chunk002_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 32 8 = some ⟨0,1431605614091973047783214186533⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk002_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 24 8 8 chunk002_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 16 8 16 chunk002_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 8 8 24 chunk002_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 2 0 8 32 chunk002_00 h01
  exact h00
theorem chunk003_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 0 8 = some ⟨0,4125970937823779235836201167308098026⟩ := by decide +kernel
theorem chunk003_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 8 8 = some ⟨0,3294760886327326626810946800238813360⟩ := by decide +kernel
theorem chunk003_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 16 8 = some ⟨0,209614188626130365669985279727664896⟩ := by decide +kernel
theorem chunk003_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 24 8 = some ⟨0,1369035804449027132808741950560503⟩ := by decide +kernel
theorem chunk003_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 32 8 = some ⟨0,1032685824499754438324050488955⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk003_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 24 8 8 chunk003_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 16 8 16 chunk003_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 8 8 24 chunk003_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 3 0 8 32 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA775B925
