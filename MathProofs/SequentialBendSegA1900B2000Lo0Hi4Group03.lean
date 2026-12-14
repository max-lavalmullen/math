import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 0 12 = some ⟨881867686362054237338872288643430979,4460529061863113456103300811111369122⟩ := by decide +kernel
theorem chunk006_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 12 12 = some ⟨4163510743950891283657760220467962890,17752279244996889193269957023252921137⟩ := by decide +kernel
theorem chunk006_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 24 12 = some ⟨2388239292734374896119924935398809518,19561357471430745051834898947189041136⟩ := by decide +kernel
theorem chunk006_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 36 12 = some ⟨-526268332990674116998137958046904267,9316238043721181378614310289913358671⟩ := by decide +kernel
theorem chunk006_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 48 12 = some ⟨-675678172155859825991595513497883694,2262822355706112610546379854433281564⟩ := by decide +kernel
theorem chunk006_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 60 12 = some ⟨-144549893621675543915602429272988398,317087377456905931076504748668379411⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk006_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 48 12 12 chunk006_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 36 12 24 chunk006_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 24 12 36 chunk006_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 12 12 48 chunk006_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 0 12 60 chunk006_00 h01
  exact h00
theorem chunk007_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 0 12 = some ⟨914979357245952189946005163099082338,6230752587970212529841327247756310275⟩ := by decide +kernel
theorem chunk007_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 12 12 = some ⟨4631134590021637323537508380891390234,23437582262130125168844497490598856610⟩ := by decide +kernel
theorem chunk007_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 24 12 = some ⟨1708226104916323753183135666889112736,24287308309110428484922917824287372453⟩ := by decide +kernel
theorem chunk007_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 36 12 = some ⟨-2173429739067594772773376511462414968,10689535079104831435427620003601611358⟩ := by decide +kernel
theorem chunk007_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 48 12 = some ⟨-1063500671473377013819301860892873917,2462690531986574892840212958398668802⟩ := by decide +kernel
theorem chunk007_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 60 12 = some ⟨-176996293151999076097225565236470197,348389547415212955002706161618781887⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk007_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 48 12 12 chunk007_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 36 12 24 chunk007_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 24 12 36 chunk007_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 12 12 48 chunk007_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 0 12 60 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
