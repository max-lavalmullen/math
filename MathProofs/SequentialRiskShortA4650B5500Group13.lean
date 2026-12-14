import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 0 12 = some ⟨184680351423421440127242099851287998,6442159857359747458782243282636290525⟩ := by decide +kernel
theorem chunk026_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 12 12 = some ⟨465074979357392352755547621968861035,9151472212009466488444378687171448503⟩ := by decide +kernel
theorem chunk026_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 24 12 = some ⟨50978682576955367438656293073276600,432320915421107395707274659438163442⟩ := by decide +kernel
theorem chunk026_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 36 12 = some ⟨313371206252801961973333483409235,2316741827142577606452284737192811⟩ := by decide +kernel
theorem chunk026_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 48 12 = some ⟨88284160000171264759961254807,3350609065517503045476681073246⟩ := by decide +kernel
theorem chunk026_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 60 12 = some ⟨2772983310723445482676726,542245855530081326971893567⟩ := by decide +kernel
theorem chunk026_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 72 12 = some ⟨9478223285627610106,9786657065393139166355⟩ := by decide +kernel
theorem chunk026_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 84 12 = some ⟨3368365370546,19032877242066928⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk026_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 72 12 12 chunk026_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 60 12 24 chunk026_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 48 12 36 chunk026_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 36 12 48 chunk026_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 24 12 60 chunk026_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 12 12 72 chunk026_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 26 0 12 84 chunk026_00 h01
  exact h00
theorem chunk027_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 0 12 = some ⟨105668344966915652516402551761740740,4613567169266250925659641849828607568⟩ := by decide +kernel
theorem chunk027_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 12 12 = some ⟨288352483899669736502863398579580047,7179767718705383739568169481650587695⟩ := by decide +kernel
theorem chunk027_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 24 12 = some ⟨33092564898781743356820048478519209,341974345846401793088569955623657723⟩ := by decide +kernel
theorem chunk027_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 36 12 = some ⟨250044117046745130989108598505582,1623524211409876051061111475936135⟩ := by decide +kernel
theorem chunk027_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 48 12 = some ⟨70054227112919258018605924517,2403428560301830331153872794373⟩ := by decide +kernel
theorem chunk027_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 60 12 = some ⟨2205857296081274242229234,412196544671425630499011466⟩ := by decide +kernel
theorem chunk027_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 72 12 = some ⟨7601508844935438014,7811774008053823735509⟩ := by decide +kernel
theorem chunk027_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 84 12 = some ⟨2770376155293,16093755349901792⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk027_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 72 12 12 chunk027_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 60 12 24 chunk027_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 48 12 36 chunk027_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 36 12 48 chunk027_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 24 12 60 chunk027_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 12 12 72 chunk027_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 27 0 12 84 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
