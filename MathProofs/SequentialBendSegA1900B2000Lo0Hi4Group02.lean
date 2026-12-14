import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 0 12 = some ⟨419184800113007789029662550842054479,1781816530344287728538970557375841993⟩ := by decide +kernel
theorem chunk004_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 12 12 = some ⟨1959794242710114004673146926254546303,7729906981599228657210370181716548428⟩ := by decide +kernel
theorem chunk004_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 24 12 = some ⟨1578415033365720725096640269464801473,9302193908697622261657202417635872595⟩ := by decide +kernel
theorem chunk004_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 36 12 = some ⟨401385321133691100048331139580894105,5108840271757674575921962143928618951⟩ := by decide +kernel
theorem chunk004_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 48 12 = some ⟨-14805832377528410359712403507622626,1474342606853595727033879537149444539⟩ := by decide +kernel
theorem chunk004_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 60 12 = some ⟨-44363460792238744666641208446236507,239671113001121865482574097183809338⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk004_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 48 12 12 chunk004_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 36 12 24 chunk004_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 24 12 36 chunk004_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 12 12 48 chunk004_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 0 12 60 chunk004_00 h01
  exact h00
theorem chunk005_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 0 12 = some ⟨670138536703348217542828731075488266,2954713666279017739172616049574522639⟩ := by decide +kernel
theorem chunk005_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 12 12 = some ⟨3123406488984370404604299386480470083,12362875598804184149101018230303583712⟩ := by decide +kernel
theorem chunk005_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 24 12 = some ⟨2163032062327125396190773966956021054,14320152553831989679670477181901451768⟩ := by decide +kernel
theorem chunk005_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 36 12 = some ⟨287591451224958441664777607764992071,7362831016205398185611745933168982333⟩ := by decide +kernel
theorem chunk005_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 48 12 = some ⟨-298188447484686873032794333154922964,1955509005052685656426155701266545502⟩ := by decide +kernel
theorem chunk005_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 60 12 = some ⟨-97645758934100875054441041568255348,290140640855415546807868098979001076⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk005_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 48 12 12 chunk005_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 36 12 24 chunk005_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 24 12 36 chunk005_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 12 12 48 chunk005_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 0 12 60 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
