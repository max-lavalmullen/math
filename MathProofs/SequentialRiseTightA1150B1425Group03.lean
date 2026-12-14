import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 0 12 = some ⟨-19913388728343549370562962465257891012,2537845315982788221765053068701937146⟩ := by decide +kernel
theorem chunk006_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 12 12 = some ⟨-58067940264332222290309150643393422131,2343557438771833034522276796323772635⟩ := by decide +kernel
theorem chunk006_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 24 12 = some ⟨-35433106053439812228100138298953842511,1013214384390281279145644142179221503⟩ := by decide +kernel
theorem chunk006_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 36 12 = some ⟨-7420057391623633763315549260936286610,319758364024247900781550561403144946⟩ := by decide +kernel
theorem chunk006_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 48 12 = some ⟨-636005800736466102257470648505389800,40883564199395102318063921885036461⟩ := by decide +kernel
theorem chunk006_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 60 12 = some ⟨-24541320664140306311710977987607472,2202123192909512767710610771071215⟩ := by decide +kernel
theorem chunk006_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 72 12 = some ⟨-453903614852555827858497886467806,53492533015876787614484323424937⟩ := by decide +kernel
theorem chunk006_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 84 12 = some ⟨-4165796609408710279782877429584,589493875284459110290157276705⟩ := by decide +kernel
theorem chunk006_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 96 12 = some ⟨-19324482130688635162636202330,3152859202937083037867894420⟩ := by decide +kernel
theorem chunk006_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 108 12 = some ⟨-46231517672068801905749939,8603372246268244131463118⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk006_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 96 12 12 chunk006_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 84 12 24 chunk006_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 72 12 36 chunk006_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 60 12 48 chunk006_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 48 12 60 chunk006_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 36 12 72 chunk006_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 24 12 84 chunk006_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 12 12 96 chunk006_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 6 0 12 108 chunk006_00 h01
  exact h00
theorem chunk007_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 0 12 = some ⟨-28856272341279072207823706086368003608,1415301233286070579204013092620151611⟩ := by decide +kernel
theorem chunk007_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 12 12 = some ⟨-80648700399180695265327912554994732398,-1337774409366360634946655927405247736⟩ := by decide +kernel
theorem chunk007_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 24 12 = some ⟨-45004845423412218675293162300422236037,-587652659052636307313205995299062243⟩ := by decide +kernel
theorem chunk007_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 36 12 = some ⟨-8279840032188101518405646717442419125,-46637083793116656468012549576426251⟩ := by decide +kernel
theorem chunk007_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 48 12 = some ⟨-615396491078715001065480073708907478,-11070623996025061276172009015060⟩ := by decide +kernel
theorem chunk007_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 60 12 = some ⟨-20524037981369884028471069528858266,429202757232535760457923260377582⟩ := by decide +kernel
theorem chunk007_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 72 12 = some ⟨-328333016627913831844993258758077,16220057866064059326211874992686⟩ := by decide +kernel
theorem chunk007_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 84 12 = some ⟨-2615314435687659342023553588166,197330177866041395863063589988⟩ := by decide +kernel
theorem chunk007_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 96 12 = some ⟨-10612174346204938807139644915,1047504556821096426868259162⟩ := by decide +kernel
theorem chunk007_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 108 12 = some ⟨-22245773744631170051950766,2703235323264268176721611⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk007_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 96 12 12 chunk007_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 84 12 24 chunk007_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 72 12 36 chunk007_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 60 12 48 chunk007_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 48 12 60 chunk007_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 36 12 72 chunk007_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 24 12 84 chunk007_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 12 12 96 chunk007_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 7 0 12 108 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
