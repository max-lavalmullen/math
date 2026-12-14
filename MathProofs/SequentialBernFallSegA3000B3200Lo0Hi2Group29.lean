import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk058_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 0 12 = some ⟨-33308510597417560851185950361016202059,-7868818359227440093336226772587152072⟩ := by decide +kernel
theorem chunk058_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 12 12 = some ⟨-119702998986566410402127443333827074883,-46954535794598530621337724072584616566⟩ := by decide +kernel
theorem chunk058_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 24 12 = some ⟨-144331669875387576055377992486564316754,-67663585461070379723537604951827827901⟩ := by decide +kernel
theorem chunk058_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 36 12 = some ⟨-99614885249362424660436730992875860826,-48082285236872664460816950892812562128⟩ := by decide +kernel
theorem chunk058_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 48 12 = some ⟨-41204111926987800101486892552828922060,-18449098048569209222422185418853531120⟩ := by decide +kernel

theorem row058 : row 58 = some (R 58) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk058_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 36 12 12 chunk058_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 24 12 24 chunk058_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 12 12 36 chunk058_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 0 12 48 chunk058_00 h01
  exact h00
theorem chunk059_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 0 12 = some ⟨-33358907818420550814438071719897481027,-7948212275255235875778616462628431113⟩ := by decide +kernel
theorem chunk059_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 12 12 = some ⟨-120354189347362610356973951515611383782,-47288066348285578860377832756464183759⟩ := by decide +kernel
theorem chunk059_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 24 12 = some ⟨-147059400019022354364105485266579797560,-68829093131474191703586102582808969744⟩ := by decide +kernel
theorem chunk059_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 36 12 = some ⟨-103482213016384126058635491553805183161,-49718630053120267708655164072966306132⟩ := by decide +kernel
theorem chunk059_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 48 12 = some ⟨-43578055341701346587624438771183122371,-19608135626263160229253238370390257168⟩ := by decide +kernel

theorem row059 : row 59 = some (R 59) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk059_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 36 12 12 chunk059_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 24 12 24 chunk059_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 12 12 36 chunk059_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 0 12 48 chunk059_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
