import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 0 12 = some ⟨931005499424759973856338276283781162,4268872265603726209915681514082174450⟩ := by decide +kernel
theorem chunk054_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 12 12 = some ⟨5463047422464232400928543092530980388,18712254227951723399491552993664135314⟩ := by decide +kernel
theorem chunk054_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 24 12 = some ⟨7298093027058090920843552977256686282,23656918616519113785670828801256443852⟩ := by decide +kernel
theorem chunk054_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 36 12 = some ⟨2944008047213883973107045262846733113,9002592082859541119442163819591732756⟩ := by decide +kernel
theorem chunk054_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 48 12 = some ⟨496272445942531999782661019116157586,1326923759071004505407790245274398564⟩ := by decide +kernel
theorem chunk054_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 60 12 = some ⟨45891034058405257899012661741692910,104315279201401558666998790368740251⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk054_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 48 12 12 chunk054_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 36 12 24 chunk054_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 24 12 36 chunk054_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 12 12 48 chunk054_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 54 0 12 60 chunk054_00 h01
  exact h00
theorem chunk055_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 0 12 = some ⟨762289342136270543836681989309537933,3606875882957938560089563311927335138⟩ := by decide +kernel
theorem chunk055_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 12 12 = some ⟨4657013108707298582113246113730916190,16555783603456605584306349922679001076⟩ := by decide +kernel
theorem chunk055_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 24 12 = some ⟨6469333721188222874226560757484385847,21769042736924949474232918152225460724⟩ := by decide +kernel
theorem chunk055_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 36 12 = some ⟨2641550374191721556897797636193784066,8377661342034927895022227960879355366⟩ := by decide +kernel
theorem chunk055_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 48 12 = some ⟨443632030253001379558687033575201507,1228447380018828898141944894460958284⟩ := by decide +kernel
theorem chunk055_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 60 12 = some ⟨40884714441922479862688774249735031,95315601966435244758490882825090430⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk055_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 48 12 12 chunk055_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 36 12 24 chunk055_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 24 12 36 chunk055_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 12 12 48 chunk055_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 55 0 12 60 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
