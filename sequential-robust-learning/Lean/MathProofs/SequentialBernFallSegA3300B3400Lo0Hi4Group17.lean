import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 0 12 = some ⟨-52971525840913665991653106874317756959,-15171133047978591291909542882392136216⟩ := by decide +kernel
theorem chunk034_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 12 12 = some ⟨-107274781455953477478058436778686605484,-48785798042680381635265383211823360998⟩ := by decide +kernel
theorem chunk034_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 24 12 = some ⟨-45971458897074597442445612547310796823,-20379201891606150780061870130519155818⟩ := by decide +kernel
theorem chunk034_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 36 12 = some ⟨-4037216687374751867386372398082454070,-209727353958606706876188803014473008⟩ := by decide +kernel
theorem chunk034_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 48 12 = some ⟨416534862095876358345216252628674615,1335025365871644167634566450653267711⟩ := by decide +kernel
theorem chunk034_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 60 12 = some ⟨80127555981649710412449774960203491,245587286942653932908876859539248678⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk034_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 48 12 12 chunk034_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 36 12 24 chunk034_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 24 12 36 chunk034_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 12 12 48 chunk034_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 34 0 12 60 chunk034_00 h01
  exact h00
theorem chunk035_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 0 12 = some ⟨-53555942472544346794622458682759806912,-15932792298966593467040766843214263375⟩ := by decide +kernel
theorem chunk035_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 12 12 = some ⟨-111206354339584327131511034206186937977,-50988539034016657202802630858005578640⟩ := by decide +kernel
theorem chunk035_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 24 12 = some ⟨-50063567873406559605137895163783826704,-22338088836438948486520478291703640213⟩ := by decide +kernel
theorem chunk035_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 36 12 = some ⟨-5121116407057028708969811057711131272,-933210773561361535636410981199288477⟩ := by decide +kernel
theorem chunk035_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 48 12 = some ⟨329305519075300901481618182996371528,1152576158804363639730130331507728634⟩ := by decide +kernel
theorem chunk035_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 60 12 = some ⟨71854156630851646275171891526572925,223484463476271081039009250420231962⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk035_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 48 12 12 chunk035_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 36 12 24 chunk035_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 24 12 36 chunk035_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 12 12 48 chunk035_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 35 0 12 60 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
