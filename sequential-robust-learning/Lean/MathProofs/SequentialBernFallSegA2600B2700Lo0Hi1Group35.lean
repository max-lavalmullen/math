import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk070_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 70 0 12 = some ⟨-17413250793289889182003003012222874509,-5328305966950872937818449728271861716⟩ := by decide +kernel
theorem chunk070_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 70 12 12 = some ⟨-85551192590902257740279824133925000631,-39565772669972697677073783580774571841⟩ := by decide +kernel
theorem chunk070_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 70 24 12 = some ⟨-155268721703034062939373909226470990721,-85573845589464738880084276068122415760⟩ := by decide +kernel
theorem chunk070_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 70 36 12 = some ⟨-184258112431777059507582342130161027350,-110348751225585466398623926232875047876⟩ := by decide +kernel

theorem row070 : row 70 = some (R 70) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk070_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 70 24 12 12 chunk070_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 70 12 12 24 chunk070_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 70 0 12 36 chunk070_00 h01
  exact h00
theorem chunk071_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 71 0 12 = some ⟨-17618446265594923091211656252107696939,-5530103463016264825656574242358043575⟩ := by decide +kernel
theorem chunk071_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 71 12 12 = some ⟨-87421228991772750281374363715257800922,-40649402049303273693971700879153665483⟩ := by decide +kernel
theorem chunk071_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 71 24 12 = some ⟨-158470559918803215475832651277114668294,-87807080905911943037084087534654805160⟩ := by decide +kernel
theorem chunk071_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 71 36 12 = some ⟨-189379099184999170330036038772315639188,-113696782922302077780580536345780687869⟩ := by decide +kernel

theorem row071 : row 71 = some (R 71) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk071_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 71 24 12 12 chunk071_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 71 12 12 24 chunk071_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 71 0 12 36 chunk071_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
