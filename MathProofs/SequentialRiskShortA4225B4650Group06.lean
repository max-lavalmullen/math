import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 0 12 = some ⟨26467988785906291983729163427002263624,80906695702368025462464742467622747639⟩ := by decide +kernel
theorem chunk012_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 12 12 = some ⟨48617497776682205237864002694302002576,86506092702445169728682546056038058745⟩ := by decide +kernel
theorem chunk012_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 24 12 = some ⟨7925751143115314053614840625906512563,19218118523294755347758746889917633869⟩ := by decide +kernel
theorem chunk012_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 36 12 = some ⟨295167713156438472670171591463886077,1172498432225096412447844269013768188⟩ := by decide +kernel
theorem chunk012_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 48 12 = some ⟨3086102355556470454139600026105114,20030815578229109169180936103074254⟩ := by decide +kernel
theorem chunk012_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 60 12 = some ⟨9153578175492368229623607933629,98482367017614882320035147484636⟩ := by decide +kernel
theorem chunk012_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 72 12 = some ⟨8113809433757528010068279273,143495570799307304629559840154⟩ := by decide +kernel
theorem chunk012_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 84 12 = some ⟨2143845058117227173533594,62813882357910542706667174⟩ := by decide +kernel
theorem chunk012_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 96 12 = some ⟨168596536046566568678,8050653576950774680756⟩ := by decide +kernel
theorem chunk012_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 108 12 = some ⟨4112703640569568,314885152190490819⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk012_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 96 12 12 chunk012_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 84 12 24 chunk012_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 72 12 36 chunk012_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 60 12 48 chunk012_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 48 12 60 chunk012_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 36 12 72 chunk012_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 24 12 84 chunk012_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 12 12 96 chunk012_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 12 0 12 108 chunk012_00 h01
  exact h00
theorem chunk013_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 0 12 = some ⟨28136910838508729771860610205287779014,84899512463138271342599607138323256228⟩ := by decide +kernel
theorem chunk013_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 12 12 = some ⟨50576970335804623907684551106333231820,88590168666745151351263212752117257558⟩ := by decide +kernel
theorem chunk013_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 24 12 = some ⟨8222492449235920651189453757591840333,19836168143827150665213770776283795194⟩ := by decide +kernel
theorem chunk013_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 36 12 = some ⟨301220128916120814584154076076188543,1225750817151429118427147331123805371⟩ := by decide +kernel
theorem chunk013_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 48 12 = some ⟨3076473600629708739935431424769836,20976269850616991985488553077287346⟩ := by decide +kernel
theorem chunk013_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 60 12 = some ⟨8999695372181519130957931773652,103390234848701362508421604314679⟩ := by decide +kernel
theorem chunk013_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 72 12 = some ⟨7891328513432497909393094352,149448412045588600932341814106⟩ := by decide +kernel
theorem chunk013_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 84 12 = some ⟨2058907159262902610434357,64089695556636698582389152⟩ := by decide +kernel
theorem chunk013_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 96 12 = some ⟨164332926469855552571,8459227550708606370207⟩ := by decide +kernel
theorem chunk013_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 108 12 = some ⟨3892802634828674,331032747188867438⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk013_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 96 12 12 chunk013_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 84 12 24 chunk013_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 72 12 36 chunk013_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 60 12 48 chunk013_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 48 12 60 chunk013_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 36 12 72 chunk013_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 24 12 84 chunk013_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 12 12 96 chunk013_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 13 0 12 108 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
