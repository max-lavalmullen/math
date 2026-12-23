import MathProofs.SequentialRiskShortA925B1050Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA925B1050
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 0 10 = some ⟨10973840670292742889646923482199839074,114345320069145819834621511783914545274⟩ := by decide +kernel
theorem chunk016_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 10 10 = some ⟨2704334642893628234538786655702372144,36404846334138729319472354816753012590⟩ := by decide +kernel
theorem chunk016_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 20 10 = some ⟨1505279564067269057355249491333229,205990256190141321598078867580063554⟩ := by decide +kernel
theorem chunk016_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 30 10 = some ⟨0,73699805574622825902784895570747⟩ := by decide +kernel
theorem chunk016_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 40 10 = some ⟨0,3976873165952483957538595273⟩ := by decide +kernel
theorem chunk016_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 50 10 = some ⟨0,36898439740740965669359⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk016_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 40 10 10 chunk016_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 30 10 20 chunk016_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 20 10 30 chunk016_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 10 10 40 chunk016_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 16 0 10 50 chunk016_00 h01
  exact h00
theorem chunk017_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 0 10 = some ⟨18877022334911045210646086219692210809,140786721939800950116544718770262273572⟩ := by decide +kernel
theorem chunk017_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 10 10 = some ⟨4417003436199523574697425467395066171,43916744883135888202829985106906848192⟩ := by decide +kernel
theorem chunk017_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 20 10 = some ⟨2960285003283523055844404867582990,208880660885320210812609134900674718⟩ := by decide +kernel
theorem chunk017_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 30 10 = some ⟨0,57875560352651810619299295122736⟩ := by decide +kernel
theorem chunk017_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 40 10 = some ⟨0,2502790428269755684873353749⟩ := by decide +kernel
theorem chunk017_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 50 10 = some ⟨0,18713381819553790433594⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk017_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 40 10 10 chunk017_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 30 10 20 chunk017_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 20 10 30 chunk017_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 10 10 40 chunk017_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 17 0 10 50 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA925B1050
