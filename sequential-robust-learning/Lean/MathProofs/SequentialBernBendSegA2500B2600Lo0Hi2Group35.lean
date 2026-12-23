import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk070_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 0 12 = some ⟨262968239557158297768911729349445321,66583532008437615273088018026123431661⟩ := by decide +kernel
theorem chunk070_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 12 12 = some ⟨45774347164744761077673837084203050900,219734963309943529328748519370259262122⟩ := by decide +kernel
theorem chunk070_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 24 12 = some ⟨53276959288735302039649941837597114079,199365716828561543644478416449089745265⟩ := by decide +kernel
theorem chunk070_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 36 12 = some ⟨-12118214579560190447178798651779223481,52489329434912035400351769575938157263⟩ := by decide +kernel
theorem chunk070_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 48 12 = some ⟨-46415397476150902078847883352940203120,-16965159571976427653609214399303019462⟩ := by decide +kernel

theorem row070 : row 70 = some (R 70) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk070_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 36 12 12 chunk070_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 24 12 24 chunk070_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 12 12 36 chunk070_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 0 12 48 chunk070_00 h01
  exact h00
theorem chunk071_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 0 12 = some ⟨2695563550797200120872849599275115170,70611275086430281205994724975752165763⟩ := by decide +kernel
theorem chunk071_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 12 12 = some ⟨55794742715720179631532391276708975062,235865429608236309971466457380239389261⟩ := by decide +kernel
theorem chunk071_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 24 12 = some ⟨66575888088635394525373633374578797986,221434291608694809840535631188814609173⟩ := by decide +kernel
theorem chunk071_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 36 12 = some ⟨-2885741734886862672340563915924321900,66874074436158786141349057054599159088⟩ := by decide +kernel
theorem chunk071_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 48 12 = some ⟨-44146238604105345866419444249225316746,-14370922679690537923634770534179885544⟩ := by decide +kernel

theorem row071 : row 71 = some (R 71) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk071_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 36 12 12 chunk071_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 24 12 24 chunk071_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 12 12 36 chunk071_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 0 12 48 chunk071_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
