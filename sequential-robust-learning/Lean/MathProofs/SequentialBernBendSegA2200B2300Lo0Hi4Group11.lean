import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 0 12 = some ⟨-108732691157837016494716908621603375351,-13337385277160373050854681182389055024⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 12 12 = some ⟨-269277552081449364553555870753398575980,-66398945163141644748565194221290750546⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 24 12 = some ⟨-143181581016368336856932132936721360903,-53796513091153825519968600886025142870⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 36 12 = some ⟨-33778067446551842998517481100390657674,-11941540333239251562405138595710980001⟩ := by decide +kernel
theorem chunk022_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 48 12 = some ⟨-2634937569549795761805027521568438296,112979937457893541907870760188325518⟩ := by decide +kernel
theorem chunk022_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 60 12 = some ⟨107068548517525740586612690985249132,715626598936986975257373077644657333⟩ := by decide +kernel
theorem chunk022_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 72 12 = some ⟨25329514536568798250564076822236742,134151910547532479929174608725352467⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk022_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 60 12 12 chunk022_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 48 12 24 chunk022_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 36 12 36 chunk022_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 24 12 48 chunk022_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 12 12 60 chunk022_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 0 12 72 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 0 12 = some ⟨-115678680956874492459254555713915537253,-13005630130564895663304836497745896997⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 12 12 = some ⟨-281214776420955829373355825805499059659,-66723131778708128017789699003142372377⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 24 12 = some ⟨-150921665854141663082319005623098500798,-57198028212828978793725706062995853187⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 36 12 = some ⟨-36274606697902807969169888105491661205,-13723101921589876238857956638586867104⟩ := by decide +kernel
theorem chunk023_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 48 12 = some ⟨-3134968417389914216183305484672739424,-231116530438654155680285553339305810⟩ := by decide +kernel
theorem chunk023_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 60 12 = some ⟨86826226224384335821491796088976198,638370896160062512420017123744053510⟩ := by decide +kernel
theorem chunk023_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 72 12 = some ⟨22873387905643905561448624573854350,123446036107408226158525761323056061⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk023_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 60 12 12 chunk023_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 48 12 24 chunk023_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 36 12 36 chunk023_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 24 12 48 chunk023_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 12 12 60 chunk023_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 0 12 72 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
