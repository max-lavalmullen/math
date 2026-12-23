import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 0 12 = some ⟨-40134514337708819703540662328234096942,-309741667688384070995866881817486078⟩ := by decide +kernel
theorem chunk008_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 12 12 = some ⟨-106318249643699825186701055890808379673,-5087305621489301305776274795007720743⟩ := by decide +kernel
theorem chunk008_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 24 12 = some ⟨-54013394672127232089967934309445627567,-1702298335658981435402304923327947158⟩ := by decide +kernel
theorem chunk008_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 36 12 = some ⟨-8742757272277504439079979317914880725,-136752621957138985990515956983312681⟩ := by decide +kernel
theorem chunk008_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 48 12 = some ⟨-564031469541775661506228064029370912,-3653012407704750377535726855170556⟩ := by decide +kernel
theorem chunk008_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 60 12 = some ⟨-16300834879953384290771070431173100,-35776590556005497007450615144220⟩ := by decide +kernel
theorem chunk008_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 72 12 = some ⟨-226247999782094670303635008671258,-51444977123576153040525386410⟩ := by decide +kernel
theorem chunk008_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 84 12 = some ⟨-1574165789589675875233368848261,20823516752413502347679281939⟩ := by decide +kernel
theorem chunk008_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 96 12 = some ⟨-5597077161625846872624286296,216681552346142884220270491⟩ := by decide +kernel
theorem chunk008_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 108 12 = some ⟨-10317649543851118648545682,632797567784425105477272⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk008_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 96 12 12 chunk008_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 84 12 24 chunk008_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 72 12 36 chunk008_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 60 12 48 chunk008_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 48 12 60 chunk008_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 36 12 72 chunk008_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 24 12 84 chunk008_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 12 12 96 chunk008_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 8 0 12 108 chunk008_00 h01
  exact h00
theorem chunk009_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 0 12 = some ⟨-54206130258452430655982021901598735080,-2356828295771089273411198481791314823⟩ := by decide +kernel
theorem chunk009_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 12 12 = some ⟨-135345274672674403682787077574417541347,-9771004218108321228219260322180426092⟩ := by decide +kernel
theorem chunk009_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 24 12 = some ⟨-62598578208083918986612529139916515643,-2837770622652417581280648888553141601⟩ := by decide +kernel
theorem chunk009_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 36 12 = some ⟨-8928511668733229857425685223512747387,-205123505385380326191352970394349205⟩ := by decide +kernel
theorem chunk009_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 48 12 = some ⟨-499619920053208580920996766265739936,-5435156867091095601602066845739764⟩ := by decide +kernel
theorem chunk009_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 60 12 = some ⟨-12583788159201314966928255993913912,-59442462381990531809975063220290⟩ := by decide +kernel
theorem chunk009_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 72 12 = some ⟨-152624399595008458341107869259285,-289442931794884461608007404492⟩ := by decide +kernel
theorem chunk009_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 84 12 = some ⟨-930166109469121125756646867212,-573161871130308745109918631⟩ := by decide +kernel
theorem chunk009_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 96 12 = some ⟨-2910562913640481481545280195,-353322474251478829260609⟩ := by decide +kernel
theorem chunk009_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 108 12 = some ⟨-4754325234185020760598185,38917882873681292526997⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk009_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 96 12 12 chunk009_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 84 12 24 chunk009_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 72 12 36 chunk009_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 60 12 48 chunk009_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 48 12 60 chunk009_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 36 12 72 chunk009_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 24 12 84 chunk009_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 12 12 96 chunk009_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 9 0 12 108 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
