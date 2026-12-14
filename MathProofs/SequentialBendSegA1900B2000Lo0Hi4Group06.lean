import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 0 12 = some ⟨-9730829014763421953521025829452511568,15728473990114730512496276924273050910⟩ := by decide +kernel
theorem chunk012_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 12 12 = some ⟨-23836125525161653181757753989206337300,33024899524488115993510478962257284841⟩ := by decide +kernel
theorem chunk012_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 24 12 = some ⟨-28163077065044312683990961470925033854,25970713036529688690472152365650932405⟩ := by decide +kernel
theorem chunk012_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 36 12 = some ⟨-11027994065903783462862129244044128391,12137958093347851227562010056013922400⟩ := by decide +kernel
theorem chunk012_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 48 12 = some ⟨-1655678690827997208934532819469387731,2680668238195609559989340240135513691⟩ := by decide +kernel
theorem chunk012_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 60 12 = some ⟨-115423991234648594632646106960854018,315648089911634930620948607272636990⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk012_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 48 12 12 chunk012_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 36 12 24 chunk012_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 24 12 36 chunk012_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 12 12 48 chunk012_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 0 12 60 chunk012_00 h01
  exact h00
theorem chunk013_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 0 12 = some ⟨-15989209626844158426413489130192471096,16731251816080334575174122545621603852⟩ := by decide +kernel
theorem chunk013_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 12 12 = some ⟨-39912700757190259153298232621611159463,27390236971349281634592145921884342220⟩ := by decide +kernel
theorem chunk013_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 24 12 = some ⟨-37035745149017949643875644828872033585,22821508373475738100320009374034951244⟩ := by decide +kernel
theorem chunk013_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 36 12 = some ⟨-11861952007294067794698429874309153926,11472509221090735038773661897051928839⟩ := by decide +kernel
theorem chunk013_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 48 12 = some ⟨-1527987498515774157679299815035501692,2563250197017650659261309597738458489⟩ := by decide +kernel
theorem chunk013_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 60 12 = some ⟨-87205949338130079880645131247656723,295470807328389183576030233641217344⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk013_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 48 12 12 chunk013_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 36 12 24 chunk013_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 24 12 36 chunk013_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 12 12 48 chunk013_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 0 12 60 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
