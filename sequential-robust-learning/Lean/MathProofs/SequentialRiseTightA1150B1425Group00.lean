import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 0 12 = some ⟨-129610367845136643339063475943460209,94197812393596549853321687646700712⟩ := by decide +kernel
theorem chunk000_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 12 12 = some ⟨-472785502775881686926908222198494316,348953256116042736513589755377178656⟩ := by decide +kernel
theorem chunk000_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 24 12 = some ⟨-399488393195160917287905545782869105,296419953946335214039958768132031397⟩ := by decide +kernel
theorem chunk000_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 36 12 = some ⟨-134236865174098522380973672605162931,100008735301881033039197567517069164⟩ := by decide +kernel
theorem chunk000_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 48 12 = some ⟨-20908462211268516678297341338814452,15658228632976473841348871325531601⟩ := by decide +kernel
theorem chunk000_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 60 12 = some ⟨-1597415616367104266157657560806931,1201009915512386918513749884600352⟩ := by decide +kernel
theorem chunk000_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 72 12 = some ⟨-61298814726794362511262069419558,46407790381554028372092733776961⟩ := by decide +kernel
theorem chunk000_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 84 12 = some ⟨-1210213705831197628284375549076,921345846873367321708958545059⟩ := by decide +kernel
theorem chunk000_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 96 12 = some ⟨-12294011892133987003873461925,9427235959632635840830319665⟩ := by decide +kernel
theorem chunk000_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 108 12 = some ⟨-64839229062340637109589385,50099323963087286013107839⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk000_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 96 12 12 chunk000_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 84 12 24 chunk000_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 72 12 36 chunk000_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 60 12 48 chunk000_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 48 12 60 chunk000_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 36 12 72 chunk000_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 24 12 84 chunk000_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 12 12 96 chunk000_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 0 0 12 108 chunk000_00 h01
  exact h00
theorem chunk001_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 0 12 = some ⟨-712455550442016730054716291770369506,438255405645704346111917315767991735⟩ := by decide +kernel
theorem chunk001_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 12 12 = some ⟨-2478412207867908256908524115258095434,1415384670747032020508246874065105861⟩ := by decide +kernel
theorem chunk001_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 24 12 = some ⟨-2055532597584566348711353667796108520,1151218976025338091669565676555904345⟩ := by decide +kernel
theorem chunk001_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 36 12 = some ⟨-678214563143567863783546106613343908,378582316552607245641087572510515661⟩ := by decide +kernel
theorem chunk001_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 48 12 = some ⟨-102894335371041570583984156034834222,57936895281330424492624787644624676⟩ := by decide +kernel
theorem chunk001_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 60 12 = some ⟨-7589822885129074588320975580202266,4401334775411139275483680515206074⟩ := by decide +kernel
theorem chunk001_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 72 12 = some ⟨-278980543652799582332774774387798,163880432246735422868514390241865⟩ := by decide +kernel
theorem chunk001_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 84 12 = some ⟨-5191023930264347181855547011999,3095739906956133258194801377425⟩ := by decide +kernel
theorem chunk001_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 96 12 = some ⟨-49318530642164034493117993544,29989658675319720236048526522⟩ := by decide +kernel
theorem chunk001_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 108 12 = some ⟨-243212393200263916944140963,152365940804505862481910169⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk001_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 96 12 12 chunk001_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 84 12 24 chunk001_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 72 12 36 chunk001_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 60 12 48 chunk001_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 48 12 60 chunk001_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 36 12 72 chunk001_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 24 12 84 chunk001_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 12 12 96 chunk001_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 1 0 12 108 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
