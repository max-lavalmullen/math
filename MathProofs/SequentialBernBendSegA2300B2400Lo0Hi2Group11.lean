import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 22 0 12 = some ⟨-63992943078882413961571030082381795918,-8402406357672294311124375293845892984⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 22 12 12 = some ⟨-199706944981298694564572682529603003913,-50865077180314767582492743929064976313⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 22 24 12 = some ⟨-148111663642360586392356721812559764613,-54647553233970055143075834345991985639⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 22 36 12 = some ⟨-53303919249140305541479405867206866470,-21105649847149141706190222921390551214⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk022_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 22 24 12 12 chunk022_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 22 12 12 24 chunk022_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 22 0 12 36 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 23 0 12 = some ⟨-70177487595117619437609666312412138070,-9832429939136912031718081217668086753⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 23 12 12 = some ⟨-214755472165851567951736028302570486969,-55202340897395065926774526814264471068⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 23 24 12 = some ⟨-157304848899876903938996076635375443778,-58978186801769713814904303570133453272⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 23 36 12 = some ⟨-56389705441433169789447518980612682242,-23766225639384874236031924772584534068⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk023_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 23 24 12 12 chunk023_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 23 12 12 24 chunk023_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 23 0 12 36 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
