import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 0 12 = some ⟨-41542546230056587907291925639351130873,18376265296653913897944785156827436188⟩ := by decide +kernel
theorem chunk016_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 12 12 = some ⟨-100097605821596557093052710441805971745,9464923758992084439794096456926848678⟩ := by decide +kernel
theorem chunk016_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 24 12 = some ⟨-63657834479184185698734210060563250152,15792007946078484583941541733452277578⟩ := by decide +kernel
theorem chunk016_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 36 12 = some ⟨-14072017332098789597852689719445735736,10480133238067547463984072509066526512⟩ := by decide +kernel
theorem chunk016_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 48 12 = some ⟨-1281296028518183034349040817938810998,2294241619900412869144544924119297225⟩ := by decide +kernel
theorem chunk016_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 60 12 = some ⟨-47127638768383047938416243968843088,237222379084331228404683496507120479⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk016_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 48 12 12 chunk016_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 36 12 24 chunk016_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 24 12 36 chunk016_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 12 12 48 chunk016_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 0 12 60 chunk016_00 h01
  exact h00
theorem chunk017_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 0 12 = some ⟨-55859207687089144954147708328067462511,16449563389025411224816109348194531913⟩ := by decide +kernel
theorem chunk017_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 12 12 = some ⟨-131441425075035540770220456950706980350,-3782841266123536582835830802962731995⟩ := by decide +kernel
theorem chunk017_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 24 12 = some ⟨-73738172330658646874696252898605075226,10053022621007476787466974752603598960⟩ := by decide +kernel
theorem chunk017_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 36 12 = some ⟨-14136250569050567492633695043980371221,9403033279349224071837173163370557771⟩ := by decide +kernel
theorem chunk017_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 48 12 = some ⟨-1112071880472860412154176190366592768,2159208608620293265611341716233913813⟩ := by decide +kernel
theorem chunk017_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 60 12 = some ⟨-29990300957353478442309656371411425,219401889016168640652380729160157932⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk017_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 48 12 12 chunk017_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 36 12 24 chunk017_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 24 12 36 chunk017_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 12 12 48 chunk017_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 0 12 60 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
