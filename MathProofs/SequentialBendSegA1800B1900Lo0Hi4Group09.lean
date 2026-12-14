import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 0 12 = some ⟨-72229345445452594905155492159913675491,13731242820043213558335660915570739333⟩ := by decide +kernel
theorem chunk018_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 12 12 = some ⟨-165614125926717250612530186306263318120,-18271866410269822487746375103929452500⟩ := by decide +kernel
theorem chunk018_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 24 12 = some ⟨-83077789943005572692365769476053443034,3901086749569858292502478267889991244⟩ := by decide +kernel
theorem chunk018_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 36 12 = some ⟨-14037179394911977957985434076233355427,8206461627826869322210584735401601038⟩ := by decide +kernel
theorem chunk018_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 48 12 = some ⟨-936747956203129031546041935771491773,2003954115382804927098215422311146948⟩ := by decide +kernel
theorem chunk018_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 60 12 = some ⟨-16143261392507629070551713196679944,201591928925332899911289963020163990⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk018_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 48 12 12 chunk018_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 36 12 24 chunk018_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 24 12 36 chunk018_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 12 12 48 chunk018_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 0 12 60 chunk018_00 h01
  exact h00
theorem chunk019_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 0 12 = some ⟨-90747449162718946522680692858583336765,10357244130997178663981750310118717389⟩ := by decide +kernel
theorem chunk019_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 12 12 = some ⟨-203696190395709775833554026107650252435,-33646952479482925669517919970714769550⟩ := by decide +kernel
theorem chunk019_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 24 12 = some ⟨-92224535758766707299450533135828138281,-2411077246939410774129367721648531659⟩ := by decide +kernel
theorem chunk019_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 36 12 = some ⟨-13911080780325850976251931391143751006,6970223248271325291601808680902160483⟩ := by decide +kernel
theorem chunk019_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 48 12 = some ⟨-781785547372442329152301904622201050,1868633245476320133219047662921936971⟩ := by decide +kernel
theorem chunk019_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 60 12 = some ⟨-5734566608855375980260599925437142,186322790137655690280043553988213321⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk019_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 48 12 12 chunk019_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 36 12 24 chunk019_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 24 12 36 chunk019_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 12 12 48 chunk019_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 0 12 60 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
