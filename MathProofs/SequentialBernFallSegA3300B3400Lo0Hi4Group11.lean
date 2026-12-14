import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 0 12 = some ⟨-12181687126745121507935381695478838344,7355222226033735527190904929945858924⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 12 12 = some ⟨-19157187080645166871470711755652032566,10318380143413720217509599630497037581⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 24 12 = some ⟨1544067731325271913142348824668883912,13648141692644791192419742636815399231⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 36 12 = some ⟨4548067449096731984378813062049810244,10599043407398089591428835845492091743⟩ := by decide +kernel
theorem chunk022_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 48 12 = some ⟨1359891333386273733468408578526620646,3314871450903735965514631619129089453⟩ := by decide +kernel
theorem chunk022_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 60 12 = some ⟨181485293420860606087680551162521716,510869850263137142034697251974744648⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk022_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 48 12 12 chunk022_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 36 12 24 chunk022_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 24 12 36 chunk022_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 12 12 48 chunk022_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 22 0 12 60 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 0 12 = some ⟨-16511967510733838416923247812539867832,5224440150174134017127965091178983129⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 12 12 = some ⟨-27539935252300046293781089240788010016,3787170998817848514319930732157656535⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 24 12 = some ⟨-1504509102772571978889796218327364114,10105706770774900777666855691748632794⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 36 12 = some ⟨4140346158233966732548243878243783168,9912765699421544275973700724633107030⟩ := by decide +kernel
theorem chunk023_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 48 12 = some ⟨1312118829643177918480350572801588055,3225883538182642133459624381865303076⟩ := by decide +kernel
theorem chunk023_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 60 12 = some ⟨175325534291318559652179059379632922,496836379510048024061111914614805065⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk023_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 48 12 12 chunk023_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 36 12 24 chunk023_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 24 12 36 chunk023_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 12 12 48 chunk023_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 23 0 12 60 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
