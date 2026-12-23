import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 0 12 = some ⟨-38723344021805518200884811627272103444,-5323235111862929454228562027762720252⟩ := by decide +kernel
theorem chunk050_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 12 12 = some ⟨-141465832848090027419913432618386660457,-37823420661799079659940171345706321000⟩ := by decide +kernel
theorem chunk050_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 24 12 = some ⟨-150349939252431159438949113657052722199,-58875543590144251939214164497899803319⟩ := by decide +kernel
theorem chunk050_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 36 12 = some ⟨-96547958348417914431068213152302643422,-51533048937613863284404072233492805044⟩ := by decide +kernel
theorem chunk050_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 48 12 = some ⟨-42563388390277538657339113982227922609,-26859861062860872422337106259907081037⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk050_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 36 12 12 chunk050_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 24 12 24 chunk050_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 12 12 36 chunk050_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 0 12 48 chunk050_00 h01
  exact h00
theorem chunk051_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 0 12 = some ⟨-38555792108835213320255048438979278910,-3865867837801155938235371877281669534⟩ := by decide +kernel
theorem chunk051_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 12 12 = some ⟨-139251454245878700001719953950693213725,-33753967045424978217897106359807268083⟩ := by decide +kernel
theorem chunk051_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 24 12 = some ⟨-147769354078711435906454652381036700746,-55720777087709387187334450887081736380⟩ := by decide +kernel
theorem chunk051_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 36 12 = some ⟨-96821743462844894306582085618806690538,-51060721458399916315291295602391836909⟩ := by decide +kernel
theorem chunk051_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 48 12 = some ⟨-43561670232232016317594267629783852244,-27594090429138565350785133502978921840⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk051_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 36 12 12 chunk051_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 24 12 24 chunk051_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 12 12 36 chunk051_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 0 12 48 chunk051_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
