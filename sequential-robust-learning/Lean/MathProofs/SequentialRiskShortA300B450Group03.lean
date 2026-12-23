import MathProofs.SequentialRiskShortA300B450Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA300B450
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 0 8 = some ⟨56332713310989881931489895902465930,40453661868059390926685550448229677604⟩ := by decide +kernel
theorem chunk006_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 8 8 = some ⟨213134436144770750099609373763675073,16141822045886972255404949041584745284⟩ := by decide +kernel
theorem chunk006_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 16 8 = some ⟨2387022076181633223399366702595646,121691313814211566905154180403458351⟩ := by decide +kernel
theorem chunk006_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 24 8 = some ⟨283439813115396556145986334179,31493991362979201170531048337010⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk006_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 16 8 8 chunk006_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 8 8 16 chunk006_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 0 8 24 chunk006_00 h01
  exact h00
theorem chunk007_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 0 8 = some ⟨7611334573196674504232693817269121,44053128911323803781670583834987092612⟩ := by decide +kernel
theorem chunk007_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 8 8 = some ⟨152287512971293782773217510257641591,17396492487074987624238510895701865609⟩ := by decide +kernel
theorem chunk007_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 16 8 = some ⟨2032941179220156806782909615057379,116066917848849518411469345947653633⟩ := by decide +kernel
theorem chunk007_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 24 8 = some ⟨175292275740964327175894781580,27227324371069722540699569845330⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk007_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 16 8 8 chunk007_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 8 8 16 chunk007_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 0 8 24 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA300B450
