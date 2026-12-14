import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 54 0 12 = some ⟨-7389858497287263419072150403760042115,-228445042546916881763289186881254717⟩ := by decide +kernel
theorem chunk054_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 54 12 12 = some ⟨-34657477711206552623448166009265731380,-7744362032941145942878569819787497089⟩ := by decide +kernel
theorem chunk054_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 54 24 12 = some ⟨-63945586464568133459653239116446067243,-21693990177498189119442280884867870859⟩ := by decide +kernel
theorem chunk054_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 54 36 12 = some ⟨-72019694275748488835435078032238202741,-29413176829809310581628036120353894368⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk054_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 54 24 12 12 chunk054_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 54 12 12 24 chunk054_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 54 0 12 36 chunk054_00 h01
  exact h00
theorem chunk055_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 55 0 12 = some ⟨-8056105707418946341378267190539126247,-576746771135477885266335668761579110⟩ := by decide +kernel
theorem chunk055_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 55 12 12 = some ⟨-38459920619817121090851032019120257623,-9978589969481646334265909415514458283⟩ := by decide +kernel
theorem chunk055_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 55 24 12 = some ⟨-70541016668975456213692695813562153092,-26177626922165407753240994630181094917⟩ := by decide +kernel
theorem chunk055_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 55 36 12 = some ⟨-79420701218523709016471096643182895824,-34895705341457606082281386441164279289⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk055_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 55 24 12 12 chunk055_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 55 12 12 24 chunk055_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 55 0 12 36 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
