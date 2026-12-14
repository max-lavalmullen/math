import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 0 12 = some ⟨-9471800084139656060090575379768800179,10204039150146371640467010699718330434⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 12 12 = some ⟨-35355726466452639691438095340764231374,25696562344500546498502845543348910468⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 24 12 = some ⟨-36667599873383368504393177486534975269,17373442228319362934238658732190197191⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 36 12 = some ⟨-12951791417007941534892539858106135487,6953510359503598241157544397520569749⟩ := by decide +kernel
theorem chunk012_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 48 12 = some ⟨-1381541928820905995073109147472080544,3205277246535293372211810303074523178⟩ := by decide +kernel
theorem chunk012_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 60 12 = some ⟨32837281471208671509401663328985847,983312910565793042819868564824638880⟩ := by decide +kernel
theorem chunk012_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 72 12 = some ⟨20029722718054038655771413291440390,181344138505432782293411172300980325⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk012_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 60 12 12 chunk012_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 48 12 24 chunk012_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 36 12 36 chunk012_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 24 12 48 chunk012_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 12 12 60 chunk012_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 0 12 72 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 0 12 = some ⟨-15452951805325604134314106623847186254,10262338459229105794785607048936699653⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 12 12 = some ⟨-54384435248136235718812762041282442849,21504298390462494529825422334502704069⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 24 12 = some ⟨-50089014313208214621695833023275940720,11852748311193942311642886901787096855⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 36 12 = some ⟨-16162950102893457923632370714231250432,4975351028856787732316639837696901573⟩ := by decide +kernel
theorem chunk013_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 48 12 = some ⟨-1558086067169129963206008295798993089,3008924621990149954067829323516790608⟩ := by decide +kernel
theorem chunk013_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 60 12 = some ⟨49151880794376238552052020157573100,1001302688878980002107206079671221485⟩ := by decide +kernel
theorem chunk013_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 72 12 = some ⟨22573413031606611416660480716280003,183417986008024365057982419391134023⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk013_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 60 12 12 chunk013_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 48 12 24 chunk013_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 36 12 36 chunk013_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 24 12 48 chunk013_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 12 12 60 chunk013_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 0 12 72 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
