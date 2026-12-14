import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 0 12 = some ⟨-4669842848979145553701864800897169205,1681547746662701344562337676256667798⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 12 12 = some ⟨-20775658054205353968232179859822798485,738484811444679146726077851903830821⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 24 12 = some ⟨-32928381034934161287515798179078937505,-4840728636797176210489346927913244080⟩ := by decide +kernel
theorem chunk026_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 36 12 = some ⟨-27507702953341876053754811905112734743,-6003870277335208589541541829850855591⟩ := by decide +kernel
theorem chunk026_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 48 12 = some ⟨-13077030667037433743438550783363040002,-2578896416266938571897254715994305411⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk026_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 36 12 12 chunk026_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 24 12 24 chunk026_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 12 12 36 chunk026_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 26 0 12 48 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 0 12 = some ⟨-5793626984628902079821074937177806915,1526086892452204798664341193520192365⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 12 12 = some ⟨-25646167587339012234868776715233832518,-1043631786677559223502817713399514067⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 24 12 = some ⟨-39087816227457597687192659654703662323,-7880952211192024983404315374398371803⟩ := by decide +kernel
theorem chunk027_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 36 12 = some ⟨-31570564480139776729870681835654062104,-8257239450650644646943188478436035639⟩ := by decide +kernel
theorem chunk027_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 48 12 = some ⟨-14649440362891337385016665525942838478,-3492759314200618945124098796616646281⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk027_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 36 12 12 chunk027_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 24 12 24 chunk027_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 12 12 36 chunk027_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 27 0 12 48 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
