import MathProofs.SequentialRiskShortA300B450Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA300B450
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 0 8 = some ⟨0,487866891320554953138014275070925965⟩ := by decide +kernel
theorem chunk000_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 8 8 = some ⟨0,292472019845448626530254056720178156⟩ := by decide +kernel
theorem chunk000_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 16 8 = some ⟨0,5666677404768194260717026046656358⟩ := by decide +kernel
theorem chunk000_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 24 8 = some ⟨0,4377131301020595578466768018802⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk000_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 16 8 8 chunk000_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 8 8 16 chunk000_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 0 8 24 chunk000_00 h01
  exact h00
theorem chunk001_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 0 8 = some ⟨0,3089172307705680248731595214764224307⟩ := by decide +kernel
theorem chunk001_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 8 8 = some ⟨4856844281375418746688653842150,1695877679154855463402746645718381002⟩ := by decide +kernel
theorem chunk001_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 16 8 = some ⟨2661611233038111054711535789947,28604516272973114045515076274519535⟩ := by decide +kernel
theorem chunk001_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 24 8 = some ⟨1266471874586187353150798086,18059485913119247184526063346090⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk001_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 16 8 8 chunk001_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 8 8 16 chunk001_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 0 8 24 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA300B450
