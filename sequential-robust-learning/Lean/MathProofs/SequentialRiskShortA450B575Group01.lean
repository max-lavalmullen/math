import MathProofs.SequentialRiskShortA450B575Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA450B575
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 2 0 8 = some ⟨0,12652868208770771464153981418067699280⟩ := by decide +kernel
theorem chunk002_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 2 8 8 = some ⟨2011734055098163078480505043992,1469472040126396794379322142729045430⟩ := by decide +kernel
theorem chunk002_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 2 16 8 = some ⟨90049401891381729574712222764,449609603515388927989542629898164⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h02 := chunk002_02
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 2 8 8 8 chunk002_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 2 0 8 16 chunk002_00 h01
  exact h00
theorem chunk003_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 3 0 8 = some ⟨0,21302477104047400093729580274799686779⟩ := by decide +kernel
theorem chunk003_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 3 8 8 = some ⟨372853074327372076819139715620035,2035874418295117949339060225779547288⟩ := by decide +kernel
theorem chunk003_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 3 16 8 = some ⟨691262580615489403262573419658,417686211779660282432680072813491⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h02 := chunk003_02
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 3 8 8 8 chunk003_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 10 24 3 0 8 16 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA450B575
