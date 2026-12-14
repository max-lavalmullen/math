import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 0 12 = some ⟨3491101951998624932814863680651948253,14506898057818954547278419657830297062⟩ := by decide +kernel
theorem chunk028_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 12 12 = some ⟨13210182735699315139770856887480532163,41217670365081220171715609391155821225⟩ := by decide +kernel
theorem chunk028_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 24 12 = some ⟨9303989863490544281343268911414002778,27542632469953270825711395610889082269⟩ := by decide +kernel
theorem chunk028_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 36 12 = some ⟨1987978378075609128814954514028055085,5383115919903972412740213412676038025⟩ := by decide +kernel
theorem chunk028_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 48 12 = some ⟨163513800910835588660062736332870622,441315597646999554789443820378813671⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk028_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 36 12 12 chunk028_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 24 12 24 chunk028_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 12 12 36 chunk028_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 28 0 12 48 chunk028_00 h01
  exact h00
theorem chunk029_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 0 12 = some ⟨2685404652363526473299625259155726059,11671264767181735186756565502619305350⟩ := by decide +kernel
theorem chunk029_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 12 12 = some ⟨10747575669754605476760471625807787531,35499487821453587226043804117601157233⟩ := by decide +kernel
theorem chunk029_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 24 12 = some ⟨7851761844821415710491222685597116287,24737789323646583128961747467984376888⟩ := by decide +kernel
theorem chunk029_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 36 12 = some ⟨1679905608163558649218794003039994862,4830045740428488156047892064163650716⟩ := by decide +kernel
theorem chunk029_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 48 12 = some ⟨141366439042435159043915153020482721,378330240823080452056933509430497439⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk029_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 36 12 12 chunk029_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 24 12 24 chunk029_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 12 12 36 chunk029_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 29 0 12 48 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
