import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 0 12 = some ⟨15764440611676350484138885388812951040,50238785038915420951685317008361537116⟩ := by decide +kernel
theorem chunk020_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 12 12 = some ⟨46606930852333850211236321196838308765,96156311638366522014535838769440720988⟩ := by decide +kernel
theorem chunk020_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 24 12 = some ⟨26811995793009006760087820593605142726,49102361386075290114556047809982131190⟩ := by decide +kernel
theorem chunk020_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 36 12 = some ⟨5145112688145762709896298705755936869,10823612629371230986386248381127247976⟩ := by decide +kernel
theorem chunk020_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 48 12 = some ⟨376535503503642127673117211873724457,1185836258821154839086666886342819564⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk020_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 36 12 12 chunk020_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 24 12 24 chunk020_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 12 12 36 chunk020_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 20 0 12 48 chunk020_00 h01
  exact h00
theorem chunk021_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 0 12 = some ⟨13867158062364207050171778165516265446,45114378328423720634701351144760683999⟩ := by decide +kernel
theorem chunk021_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 12 12 = some ⟨41401225914836500923617440835400911585,89073866926290077009104987999463722441⟩ := by decide +kernel
theorem chunk021_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 24 12 = some ⟨24187481862051160189957558830809061384,46652167945555518644047724305983486650⟩ := by decide +kernel
theorem chunk021_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 36 12 = some ⟨4794824061602350750660132926869463859,9946577200310942273611786225352883313⟩ := by decide +kernel
theorem chunk021_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 48 12 = some ⟨347764941611403123803749557252060358,1079162773438101055380199328128715533⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk021_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 36 12 12 chunk021_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 24 12 24 chunk021_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 12 12 36 chunk021_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 21 0 12 48 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
