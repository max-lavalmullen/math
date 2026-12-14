import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 18 0 12 = some ⟨-9115547110803785309407830514847688533,3293591383802012517572568142430055743⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 18 12 12 = some ⟨-35188115496359329083037734752697245238,1645846631205083931312997989900822749⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 18 24 12 = some ⟨-39742186863658386486576474892637474651,-4041071708662798998740066054679095473⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 18 36 12 = some ⟨-18938473702107306554148813044316672139,-2157404413083494342098417449697098929⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk018_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 18 24 12 12 chunk018_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 18 12 12 24 chunk018_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 18 0 12 36 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 19 0 12 = some ⟨-12041974770323166178916701488423838490,2551483628689897152232103229310672539⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 19 12 12 = some ⟨-45495421324676628635688922812209294485,-2478471379221094713619107180593055579⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 19 24 12 = some ⟨-48229641111263567807420459299308882140,-8412979390388519900414490654786278771⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 19 36 12 = some ⟨-21976306294953032472574639247987302876,-3856540693648943097067226950423660355⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk019_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 19 24 12 12 chunk019_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 19 12 12 24 chunk019_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 19 0 12 36 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
