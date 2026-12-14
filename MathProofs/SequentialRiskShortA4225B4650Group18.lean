import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 0 12 = some ⟨453301919500141332001411850074172347,4178456930890308706359655943662982994⟩ := by decide +kernel
theorem chunk036_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 12 12 = some ⟨1770256623780006661469933571353350835,12964695528747537970896621580687628432⟩ := by decide +kernel
theorem chunk036_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 24 12 = some ⟨552678278952951156396633875432821074,3323313623489125989548757942746950975⟩ := by decide +kernel
theorem chunk036_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 36 12 = some ⟨29482256146388006318030881561479466,118786523885149276808696801163927084⟩ := by decide +kernel
theorem chunk036_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 48 12 = some ⟨319755830891276315082954991936771,1498903808956575591241279668348228⟩ := by decide +kernel
theorem chunk036_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 60 12 = some ⟨785719825900546163935144282136,7834681886979829414722184616350⟩ := by decide +kernel
theorem chunk036_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 72 12 = some ⟨589667019301024155107605246,12531671840133724220786746524⟩ := by decide +kernel
theorem chunk036_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 84 12 = some ⟨135672184197892478363613,6182385758867513044680200⟩ := by decide +kernel
theorem chunk036_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 96 12 = some ⟨9482609834879184728,916565440884592443448⟩ := by decide +kernel
theorem chunk036_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 108 12 = some ⟨198530086796560,41222854241935248⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk036_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 96 12 12 chunk036_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 84 12 24 chunk036_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 72 12 36 chunk036_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 60 12 48 chunk036_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 48 12 60 chunk036_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 36 12 72 chunk036_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 24 12 84 chunk036_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 12 12 96 chunk036_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 36 0 12 108 chunk036_00 h01
  exact h00
theorem chunk037_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 0 12 = some ⟨319347621225787345033841781862681882,3204970961774510243988823535154118902⟩ := by decide +kernel
theorem chunk037_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 12 12 = some ⟨1352975825786551928526602228428494603,11078016552018012328010240612536601869⟩ := by decide +kernel
theorem chunk037_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 24 12 = some ⟨434637355529180358176976973213127140,2957912255202841644968385249041192387⟩ := by decide +kernel
theorem chunk037_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 36 12 = some ⟨23318081115479980898816597668865320,104963676135981592770420971127677982⟩ := by decide +kernel
theorem chunk037_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 48 12 = some ⟨268518972173407974158170335946718,1242907482087527864673497800589332⟩ := by decide +kernel
theorem chunk037_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 60 12 = some ⟨653528518578722801699235437581,6506852744510908701574524710686⟩ := by decide +kernel
theorem chunk037_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 72 12 = some ⟨495942156781346117089077623,10471750695840385426954548625⟩ := by decide +kernel
theorem chunk037_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 84 12 = some ⟨112463521893232150365184,5171861232389743501467758⟩ := by decide +kernel
theorem chunk037_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 96 12 = some ⟨7755491713218940338,773195940544679116357⟩ := by decide +kernel
theorem chunk037_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 108 12 = some ⟨160871685991923,35100853748216089⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk037_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 96 12 12 chunk037_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 84 12 24 chunk037_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 72 12 36 chunk037_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 60 12 48 chunk037_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 48 12 60 chunk037_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 36 12 72 chunk037_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 24 12 84 chunk037_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 12 12 96 chunk037_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 37 0 12 108 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
