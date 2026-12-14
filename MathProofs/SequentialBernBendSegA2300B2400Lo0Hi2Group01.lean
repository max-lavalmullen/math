import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 2 0 12 = some ⟨32277880954849207732633608104241717,166527737795783013163374682737449248⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 2 12 12 = some ⟨180909885842604893314026417251536507,867074797875519497942811788380790487⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 2 24 12 = some ⟨280971012078375949275701845803202819,1441411550017305168867725670828837422⟩ := by decide +kernel
theorem chunk002_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 2 36 12 = some ⟨236227534206705367911470591031156485,1349462811399307986959245014784277573⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk002_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 2 24 12 12 chunk002_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 2 12 12 24 chunk002_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 2 0 12 36 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 3 0 12 = some ⟨98742399629081465122371843690343123,382657583745887866597008115157440971⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 3 12 12 = some ⟨551036446020090473887145485807979291,1962651790626387901288356966317579519⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 3 24 12 = some ⟨822052558426226606284568702365129204,3171049541374936062781465019765367747⟩ := by decide +kernel
theorem chunk003_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 3 36 12 = some ⟨652439793611389800095825279010589329,2868252682560654440435912668500277354⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk003_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 3 24 12 12 chunk003_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 3 12 12 24 chunk003_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 3 0 12 36 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
