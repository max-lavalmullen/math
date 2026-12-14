import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 0 12 = some ⟨-12981477590873993578138486156169324391,-649111262689509887818949074446529985⟩ := by decide +kernel
theorem chunk032_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 12 12 = some ⟨-55795517715295201399979800799414428638,-14040825376637052021049723153625850391⟩ := by decide +kernel
theorem chunk032_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 24 12 = some ⟨-73942248881768046318215445718671689412,-27264261221935722905233306336941476860⟩ := by decide +kernel
theorem chunk032_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 36 12 = some ⟨-51505036766221913426992021468061646658,-21649118671817390329662309108218610539⟩ := by decide +kernel
theorem chunk032_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 48 12 = some ⟨-21892452383327549295458908270430739229,-8514708364724033874157018898261421542⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk032_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 36 12 12 chunk032_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 24 12 24 chunk032_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 12 12 36 chunk032_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 32 0 12 48 chunk032_00 h01
  exact h00
theorem chunk033_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 0 12 = some ⟨-14683848077813706701323247262875990833,-1175253482043991664893529895228906775⟩ := by decide +kernel
theorem chunk033_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 12 12 = some ⟨-62876958653234315727288075165862513257,-17024538122299715874911552380848404177⟩ := by decide +kernel
theorem chunk033_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 24 12 = some ⟨-81261611850321823956158774857592758800,-31504526619135073498255827084364999323⟩ := by decide +kernel
theorem chunk033_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 36 12 = some ⟨-55305671836939428770676774665469532094,-24419097017968897681026826966550978388⟩ := by decide +kernel
theorem chunk033_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 48 12 = some ⟨-23257404558234574751239281281988126187,-9524368671615133427613134726361373450⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk033_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 36 12 12 chunk033_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 24 12 24 chunk033_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 12 12 36 chunk033_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 33 0 12 48 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
