import MathProofs.SequentialVariableRiskSlab575775Values
open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.VariableRiskSlab575775
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk04_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 0 16 = some ⟨0,20280704849763717220161030304849843669⟩ := by decide +kernel
theorem chunk04_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 16 16 = some ⟨0,45806274178325625196296553537274607⟩ := by decide +kernel

theorem row04 : row 4 = some (R 4) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 0 16 16 chunk04_0 chunk04_1
theorem chunk05_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 0 16 = some ⟨0,23442928200490274062487562811725480175⟩ := by decide +kernel
theorem chunk05_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 16 16 = some ⟨20415346284711188176217,38816920498884780751572641920095953⟩ := by decide +kernel

theorem row05 : row 5 = some (R 5) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 0 16 16 chunk05_0 chunk05_1
theorem chunk06_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 0 16 = some ⟨0,23417192493784087850919124643585072874⟩ := by decide +kernel
theorem chunk06_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 16 16 = some ⟨279033301690714587888988,30980866535482491006350274017963877⟩ := by decide +kernel

theorem row06 : row 6 = some (R 6) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 6 0 16 16 chunk06_0 chunk06_1
theorem chunk07_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 0 16 = some ⟨0,28084609060419855057129154985169484950⟩ := by decide +kernel
theorem chunk07_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 16 16 = some ⟨382476050181708943445717,23236268992104607498036610612411890⟩ := by decide +kernel

theorem row07 : row 7 = some (R 7) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 7 0 16 16 chunk07_0 chunk07_1
#print axioms row04

end MathProofs.SequentialRobustLearning.VariableRiskSlab575775
