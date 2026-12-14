import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 0 12 = some ⟨4777111379097785322575090253636016102,24323585049093388527226781128825847313⟩ := by decide +kernel
theorem chunk028_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 12 12 = some ⟨11309899505987575493760827722262124090,41125069031166504518045675031871495278⟩ := by decide +kernel
theorem chunk028_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 24 12 = some ⟨2965422245214392610934645264577227329,8839500781559637494867466486300646440⟩ := by decide +kernel
theorem chunk028_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 36 12 = some ⟨127965066661728907345871680529274137,409645332577273829350371614264555511⟩ := by decide +kernel
theorem chunk028_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 48 12 = some ⟨1089767554111904786541113446001887,6882373280588986059426504676985254⟩ := by decide +kernel
theorem chunk028_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 60 12 = some ⟨2825511345311306520202748015605,34262883673413031535782612170531⟩ := by decide +kernel
theorem chunk028_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 72 12 = some ⟨2211780800909535890252717937,52690372243418652858118276097⟩ := by decide +kernel
theorem chunk028_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 84 12 = some ⟨531743998824263655077259,24479456249317213286628969⟩ := by decide +kernel
theorem chunk028_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 96 12 = some ⟨38529543438757904735,3452552785920203633499⟩ := by decide +kernel
theorem chunk028_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 108 12 = some ⟨843563628045426,149201440639472762⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk028_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 96 12 12 chunk028_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 84 12 24 chunk028_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 72 12 36 chunk028_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 60 12 48 chunk028_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 48 12 60 chunk028_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 36 12 72 chunk028_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 24 12 84 chunk028_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 12 12 96 chunk028_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 28 0 12 108 chunk028_00 h01
  exact h00
theorem chunk029_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 0 12 = some ⟨3734928693971801737017222897956735722,20222849484684668303136813712928935789⟩ := by decide +kernel
theorem chunk029_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 12 12 = some ⟨9378930673093077531014463112540653952,36832045275339386224798304055070082337⟩ := by decide +kernel
theorem chunk029_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 24 12 = some ⟨2514829812018179763925146806576956628,8058363088236804006209314838889890775⟩ := by decide +kernel
theorem chunk029_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 36 12 = some ⟨114964715503907433563505400750083717,353827919009391748625593707099115711⟩ := by decide +kernel
theorem chunk029_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 48 12 = some ⟨979697657956840883644060842915473,5881962933823215862865976458628006⟩ := by decide +kernel
theorem chunk029_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 60 12 = some ⟨2499696122402844417494633894393,29451935280578528963648515938935⟩ := by decide +kernel
theorem chunk029_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 72 12 = some ⟨1950029960349029338995109299,45019351001119639363299437148⟩ := by decide +kernel
theorem chunk029_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 84 12 = some ⟨459663447375884818032375,21496382409049495985407703⟩ := by decide +kernel
theorem chunk029_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 96 12 = some ⟨33083018130899925326,3031851271569678573439⟩ := by decide +kernel
theorem chunk029_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 108 12 = some ⟨728274648145744,131315198376736885⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk029_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 96 12 12 chunk029_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 84 12 24 chunk029_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 72 12 36 chunk029_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 60 12 48 chunk029_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 48 12 60 chunk029_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 36 12 72 chunk029_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 24 12 84 chunk029_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 12 12 96 chunk029_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 29 0 12 108 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
