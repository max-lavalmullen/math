import MathProofs.SequentialRiskShortA775B925Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA775B925
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 0 8 = some ⟨0,268052308998001511202778936250344000⟩ := by decide +kernel
theorem chunk000_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 8 8 = some ⟨0,320186263701212391784257268176979411⟩ := by decide +kernel
theorem chunk000_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 16 8 = some ⟨0,32791426584589232569603889558096957⟩ := by decide +kernel
theorem chunk000_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 24 8 = some ⟨0,399394490896612049432131354341735⟩ := by decide +kernel
theorem chunk000_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 32 8 = some ⟨0,620626912225522138698195772169⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk000_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 24 8 8 chunk000_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 16 8 16 chunk000_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 8 8 24 chunk000_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 0 0 8 32 chunk000_00 h01
  exact h00
theorem chunk001_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 0 8 = some ⟨0,1165181727284926589587952305065686153⟩ := by decide +kernel
theorem chunk001_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 8 8 = some ⟨0,1178231921983114228780675731833026077⟩ := by decide +kernel
theorem chunk001_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 16 8 = some ⟨0,104554310079447961272327623391926447⟩ := by decide +kernel
theorem chunk001_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 24 8 = some ⟨0,1070475140964001991835172717819101⟩ := by decide +kernel
theorem chunk001_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 32 8 = some ⟨0,1368471129132358062897897685906⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk001_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 24 8 8 chunk001_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 16 8 16 chunk001_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 8 8 24 chunk001_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 1 0 8 32 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA775B925
