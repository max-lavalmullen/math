import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 0 12 = some ⟨-24089088568318184058790987380090345251,16537202882619500900687316693356006811⟩ := by decide +kernel
theorem chunk014_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 12 12 = some ⟨-60154546536555362612662795910846022206,19349917668422857186984039373463643919⟩ := by decide +kernel
theorem chunk014_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 24 12 = some ⟨-46341941963923487761468675373584675997,19072402747433495362809228560580990791⟩ := by decide +kernel
theorem chunk014_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 36 12 = some ⟨-12482123116406139318298795426331274391,10736433350728737982584651170219269990⟩ := by decide +kernel
theorem chunk014_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 48 12 = some ⟨-1363693863600945041868173538038927743,2432364443735723311678662144422847668⟩ := by decide +kernel
theorem chunk014_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 60 12 = some ⟨-62242209737716152700795870656122202,276944552307543956684527906032986937⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk014_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 48 12 12 chunk014_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 36 12 24 chunk014_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 24 12 36 chunk014_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 12 12 48 chunk014_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 0 12 60 chunk014_00 h01
  exact h00
theorem chunk015_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 0 12 = some ⟨-34250637198773809041896473423096631313,15833199046749410783407605837274652277⟩ := by decide +kernel
theorem chunk015_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 12 12 = some ⟨-83936911589558109569297167944862052594,9104838748221710586323306406984949437⟩ := by decide +kernel
theorem chunk015_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 24 12 = some ⟨-55486932756985271836770783269752592418,14369348814145447576506311449869636994⟩ := by decide +kernel
theorem chunk015_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 36 12 = some ⟨-12763448545064376873298716577203883503,9812995198173164633348972790652062213⟩ := by decide +kernel
theorem chunk015_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 48 12 = some ⟨-1189608862059194839980201080298964058,2300604365970412507765269105996955638⟩ := by decide +kernel
theorem chunk015_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 60 12 = some ⟨-40089502828648311720442511798906482,258393971270463434385182962944110901⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk015_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 48 12 12 chunk015_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 36 12 24 chunk015_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 24 12 36 chunk015_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 12 12 48 chunk015_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 0 12 60 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
