import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 0 12 = some ⟨1622588055091642579223312117299376841,9686869744562837093236857438268181188⟩ := by decide +kernel
theorem chunk004_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 12 12 = some ⟨6475806021787792992574089914357100785,29279900328678093623564368607489075566⟩ := by decide +kernel
theorem chunk004_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 24 12 = some ⟨4606933159419507518314091807632574449,19306480455637221395364076063127679299⟩ := by decide +kernel
theorem chunk004_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 36 12 = some ⟨1182743276691339677615388762049778911,4968398328226461807939866521033460417⟩ := by decide +kernel
theorem chunk004_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 48 12 = some ⟨132628509506055480788038217276088981,599819376041881997668583939796917863⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk004_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 36 12 12 chunk004_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 24 12 24 chunk004_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 12 12 36 chunk004_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 4 0 12 48 chunk004_00 h01
  exact h00
theorem chunk005_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 0 12 = some ⟨3161552377613722981258801203732298587,15028778666022231055238439769935531333⟩ := by decide +kernel
theorem chunk005_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 12 12 = some ⟨12237282291618913314127092235974882833,42641834733505814153564377297309924684⟩ := by decide +kernel
theorem chunk005_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 24 12 = some ⟨8176764596332091371840634413974240574,26608356722162860076020500203054894559⟩ := by decide +kernel
theorem chunk005_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 36 12 = some ⟨1955368858093052355534863186534960554,6598209332692283322832568144784277739⟩ := by decide +kernel
theorem chunk005_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 48 12 = some ⟨204673956781873479229074076553618400,785820724258231937425593367412329831⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk005_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 36 12 12 chunk005_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 24 12 24 chunk005_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 12 12 36 chunk005_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 5 0 12 48 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
