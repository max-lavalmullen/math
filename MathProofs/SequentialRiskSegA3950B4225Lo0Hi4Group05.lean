import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 0 12 = some ⟨15777503938959547403709335355630097384,50231990150527455933786004150979499806⟩ := by decide +kernel
theorem chunk010_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 12 12 = some ⟨54370514949746279244397602906194001334,101570278025001802811212436141825652375⟩ := by decide +kernel
theorem chunk010_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 24 12 = some ⟨28149014348103193569711414854366158712,53881878520494223903238090042462234680⟩ := by decide +kernel
theorem chunk010_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 36 12 = some ⟨5289709158534780896283136700485608345,12855870982375736050311373577281512510⟩ := by decide +kernel
theorem chunk010_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 48 12 = some ⟨459151389515339441367992818884659547,1502424064680632444112720650087620854⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk010_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 36 12 12 chunk010_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 24 12 24 chunk010_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 12 12 36 chunk010_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 10 0 12 48 chunk010_00 h01
  exact h00
theorem chunk011_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 0 12 = some ⟨18031156339722906533624309521701654605,55953995878028677133422710098454748422⟩ := by decide +kernel
theorem chunk011_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 12 12 = some ⟨60773323092970483361752724602467307927,108442602969472985654566226856357950730⟩ := by decide +kernel
theorem chunk011_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 24 12 = some ⟨30798117919226832797596941978735563024,56357868267745658111545143266294469454⟩ := by decide +kernel
theorem chunk011_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 36 12 = some ⟨5647447073209373189046698975807515222,13489585227864616322114151871644810501⟩ := by decide +kernel
theorem chunk011_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 48 12 = some ⟨480682678206383737733111187612760099,1572986177043764563799119533115269636⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk011_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 36 12 12 chunk011_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 24 12 24 chunk011_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 12 12 36 chunk011_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 11 0 12 48 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
