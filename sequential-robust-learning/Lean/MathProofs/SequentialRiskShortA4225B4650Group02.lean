import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 0 12 = some ⟨2035860313772067725682681773292193373,14868215146899873299970839049863884338⟩ := by decide +kernel
theorem chunk004_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 12 12 = some ⟨4964492055562368727796173393989651130,25796540512070399354868136201421382560⟩ := by decide +kernel
theorem chunk004_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 24 12 = some ⟨1238540396237842957648064922500154288,6091949932794519866546014160594279182⟩ := by decide +kernel
theorem chunk004_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 36 12 = some ⟨65187571337665475908144208230415798,351849597069752413839287121200836945⟩ := by decide +kernel
theorem chunk004_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 48 12 = some ⟨867581427733688720368952150766041,5785258678773473699180727788130492⟩ := by decide +kernel
theorem chunk004_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 60 12 = some ⟨3178329746147039126330309226735,28524624056394484945131451828708⟩ := by decide +kernel
theorem chunk004_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 72 12 = some ⟨3294670774479717867729382787,42585120535638793000320022901⟩ := by decide +kernel
theorem chunk004_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 84 12 = some ⟨1008504605775666253023625,19027766823848825327788200⟩ := by decide +kernel
theorem chunk004_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 96 12 = some ⟨89288187033710287129,2512231646245527695682⟩ := by decide +kernel
theorem chunk004_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 108 12 = some ⟨2365599988769402,99414406969062921⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk004_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 96 12 12 chunk004_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 84 12 24 chunk004_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 72 12 36 chunk004_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 60 12 48 chunk004_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 48 12 60 chunk004_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 36 12 72 chunk004_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 24 12 84 chunk004_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 12 12 96 chunk004_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 4 0 12 108 chunk004_00 h01
  exact h00
theorem chunk005_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 0 12 = some ⟨4028140015821604139448148035224731241,22514461233790416918258833109745680461⟩ := by decide +kernel
theorem chunk005_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 12 12 = some ⟨9215732505800002275229527948656192103,36603883002783444117382395903393224759⟩ := by decide +kernel
theorem chunk005_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 24 12 = some ⟨2137099466797546566237882214995588380,8238739624606074373251885981328119437⟩ := by decide +kernel
theorem chunk005_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 36 12 = some ⟨103275000898011293516231135241620257,470578844093352162053679771468973478⟩ := by decide +kernel
theorem chunk005_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 48 12 = some ⟨1274687341224592159722075353660453,7840863461128381287521654027814733⟩ := by decide +kernel
theorem chunk005_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 60 12 = some ⟨4461657109431465536065915230005,38937902281089320360220963478076⟩ := by decide +kernel
theorem chunk005_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 72 12 = some ⟨4427052472023667378047088082,58637510633701101082064286541⟩ := by decide +kernel
theorem chunk005_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 84 12 = some ⟨1303287995851034985955737,25784189547887055841629988⟩ := by decide +kernel
theorem chunk005_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 96 12 = some ⟨114952555471244700175,3455000055266215872974⟩ := by decide +kernel
theorem chunk005_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 108 12 = some ⟨2930192017792343,134909240499094287⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk005_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 96 12 12 chunk005_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 84 12 24 chunk005_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 72 12 36 chunk005_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 60 12 48 chunk005_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 48 12 60 chunk005_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 36 12 72 chunk005_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 24 12 84 chunk005_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 12 12 96 chunk005_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 5 0 12 108 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
