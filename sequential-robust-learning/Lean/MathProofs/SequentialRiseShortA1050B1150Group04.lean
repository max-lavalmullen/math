import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 0 12 = some ⟨-40873115003028703446793954808835501229,8184148556189298464053565157939424471⟩ := by decide +kernel
theorem chunk008_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 12 12 = some ⟨-66679538155788827717531480316173530838,3460447773804728849807991273603979780⟩ := by decide +kernel
theorem chunk008_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 24 12 = some ⟨-14471066256394593491859469802226649142,1111461048852105347955508653924076664⟩ := by decide +kernel
theorem chunk008_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 36 12 = some ⟨-679281648391297557097806091090386688,90088224237659165121327205322950117⟩ := by decide +kernel
theorem chunk008_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 48 12 = some ⟨-8824030821160766874246356825256107,1782417500890292116015082195052182⟩ := by decide +kernel
theorem chunk008_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 60 12 = some ⟨-36286545479129707621250674365667,9575083275858280389221131708224⟩ := by decide +kernel
theorem chunk008_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 72 12 = some ⟨-51396105948144056043789393493,16700358596843813407968593042⟩ := by decide +kernel
theorem chunk008_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 84 12 = some ⟨-25652970450529752004754157,9812132572784607252907936⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk008_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 72 12 12 chunk008_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 60 12 24 chunk008_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 48 12 36 chunk008_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 36 12 48 chunk008_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 24 12 60 chunk008_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 12 12 72 chunk008_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 8 0 12 84 chunk008_00 h01
  exact h00
theorem chunk009_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 0 12 = some ⟨-55856202945688279893851448237777287870,5798302509573261101163971343929073238⟩ := by decide +kernel
theorem chunk009_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 12 12 = some ⟨-87600433987819888576093511906360948431,-1286178948443550096614280135636885441⟩ := by decide +kernel
theorem chunk009_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 24 12 = some ⟨-16438763895988965378916978529916300504,12042972239064690913081030607154848⟩ := by decide +kernel
theorem chunk009_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 36 12 = some ⟨-645088434405657071018242952445343347,41166397486255015846361269297927830⟩ := by decide +kernel
theorem chunk009_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 48 12 = some ⟨-7009471025328542468083449405596373,940730585218337816818715213125792⟩ := by decide +kernel
theorem chunk009_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 60 12 = some ⟨-24097621300033936219231281416131,4647736872081080751427216221904⟩ := by decide +kernel
theorem chunk009_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 72 12 = some ⟨-28565967529141532252590139638,7538791028858646537630549790⟩ := by decide +kernel
theorem chunk009_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 84 12 = some ⟨-12120183833274261175938478,3907002561240914132029971⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk009_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 72 12 12 chunk009_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 60 12 24 chunk009_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 48 12 36 chunk009_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 36 12 48 chunk009_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 24 12 60 chunk009_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 12 12 72 chunk009_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 9 0 12 84 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
