import MathProofs.SequentialRiskShortA925B1050Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA925B1050
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 0 10 = some ⟨0,1930011828991764493479469126826512772⟩ := by decide +kernel
theorem chunk004_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 10 10 = some ⟨0,1442058789283977145481187013920078724⟩ := by decide +kernel
theorem chunk004_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 20 10 = some ⟨0,117013691894536067717610431066757134⟩ := by decide +kernel
theorem chunk004_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 30 10 = some ⟨0,1261745667418679004080632707062779⟩ := by decide +kernel
theorem chunk004_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 40 10 = some ⟨0,1863323335506979019490218632877⟩ := by decide +kernel
theorem chunk004_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 50 10 = some ⟨0,427835331280028772503142954⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk004_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 40 10 10 chunk004_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 30 10 20 chunk004_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 20 10 30 chunk004_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 10 10 40 chunk004_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 4 0 10 50 chunk004_00 h01
  exact h00
theorem chunk005_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 0 10 = some ⟨0,3042606946590323683577885316939734757⟩ := by decide +kernel
theorem chunk005_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 10 10 = some ⟨0,1945227525578826212581866155861115314⟩ := by decide +kernel
theorem chunk005_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 20 10 = some ⟨0,115835657257995683118565668281223185⟩ := by decide +kernel
theorem chunk005_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 30 10 = some ⟨0,1002314779314401882742859182607948⟩ := by decide +kernel
theorem chunk005_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 40 10 = some ⟨0,1337431134626404670790469190796⟩ := by decide +kernel
theorem chunk005_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 50 10 = some ⟨0,236667077568375054433380556⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk005_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 40 10 10 chunk005_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 30 10 20 chunk005_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 20 10 30 chunk005_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 10 10 40 chunk005_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 5 0 10 50 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA925B1050
