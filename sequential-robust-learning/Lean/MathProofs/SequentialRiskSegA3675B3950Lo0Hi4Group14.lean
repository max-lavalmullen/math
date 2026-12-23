import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 0 12 = some ⟨18473837157354706553866150604486962672,51359519243491949967003269398020093365⟩ := by decide +kernel
theorem chunk028_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 12 12 = some ⟨67807858612875099611851935760623641500,117014323504831283430929183555582513617⟩ := by decide +kernel
theorem chunk028_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 24 12 = some ⟨53673806693428118408384053984053909873,77620432567238281930915292702739316464⟩ := by decide +kernel
theorem chunk028_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 36 12 = some ⟨17950833984421335468751044566331416875,27857911604505029826311160946368578680⟩ := by decide +kernel
theorem chunk028_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 48 12 = some ⟨2971929972041833270081631546814480450,5935391059807157128626525685978811972⟩ := by decide +kernel
theorem chunk028_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 60 12 = some ⟨286645432412863225620024155806822898,731871053959800764914205383697041874⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk028_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 48 12 12 chunk028_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 36 12 24 chunk028_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 24 12 36 chunk028_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 12 12 48 chunk028_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 28 0 12 60 chunk028_00 h01
  exact h00
theorem chunk029_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 0 12 = some ⟨17962961944389586773472301433270571539,50217767065740570140553419993466207095⟩ := by decide +kernel
theorem chunk029_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 12 12 = some ⟨65457069272993352934966400739291044505,114654132856839838028420083792322316477⟩ := by decide +kernel
theorem chunk029_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 24 12 = some ⟨51949605872623096983927333703230894509,76794538451529713684310756013268865832⟩ := by decide +kernel
theorem chunk029_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 36 12 = some ⟨17631985059172737817850708258978357339,27178279740311767605727833461453195383⟩ := by decide +kernel
theorem chunk029_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 48 12 = some ⟨2893865590963820769240660516570587636,5766977893803991893002385469451024717⟩ := by decide +kernel
theorem chunk029_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 60 12 = some ⟨275192942946687682560784233938159177,703990113973556899836216264576268640⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk029_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 48 12 12 chunk029_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 36 12 24 chunk029_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 24 12 36 chunk029_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 12 12 48 chunk029_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 29 0 12 60 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
