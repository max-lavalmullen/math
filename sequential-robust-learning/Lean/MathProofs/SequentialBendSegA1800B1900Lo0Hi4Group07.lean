import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 0 12 = some ⟨-20323116385112125798472049280099938239,19713122066526612108945293618403794996⟩ := by decide +kernel
theorem chunk014_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 12 12 = some ⟨-49967380331118156441715452352279720099,30979105232521072629306474301572020750⟩ := by decide +kernel
theorem chunk014_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 24 12 = some ⟨-43771783303720274875299854107831710001,25502225827926214617020140248443702521⟩ := by decide +kernel
theorem chunk014_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 36 12 = some ⟨-13256394476081701400896133548201550208,12385452287573780430249832044296785305⟩ := by decide +kernel
theorem chunk014_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 48 12 = some ⟨-1626632073301686665729173845583557427,2597820112159127876030802275089240144⟩ := by decide +kernel
theorem chunk014_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 14 60 12 = some ⟨-92029895929094243405549325722012202,278690317285140885759536598441447688⟩ := by decide +kernel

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
theorem chunk015_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 0 12 = some ⟨-29971252249032878946744129276801679427,19747433940349379495373806460000638313⟩ := by decide +kernel
theorem chunk015_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 12 12 = some ⟨-73259115728823918229627708656492273258,21879358193502629016367178223918747963⟩ := by decide +kernel
theorem chunk015_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 24 12 = some ⟨-53952618531374692674252581761051990423,21252037133802251548739189546619944350⟩ := by decide +kernel
theorem chunk015_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 36 12 = some ⟨-13867708437447570860021961925296847622,11544615344260314133524981226306855438⟩ := by decide +kernel
theorem chunk015_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 48 12 = some ⟨-1469092080710808073329329448377960828,2455030335584324050078669702406096867⟩ := by decide +kernel
theorem chunk015_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 15 60 12 = some ⟨-68323493186357674264342148907906159,257567595994648110084992033830524557⟩ := by decide +kernel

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

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
