import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk066_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 0 12 = some ⟨-11307575666448598961046368539292086742,49140000525905467703488082130533280469⟩ := by decide +kernel
theorem chunk066_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 12 12 = some ⟨2981158993413058789775357070747171065,151763350370588432675478434796767861992⟩ := by decide +kernel
theorem chunk066_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 24 12 = some ⟨1801939985316868129556055972440253271,115564827996827096056499248844859740697⟩ := by decide +kernel
theorem chunk066_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 36 12 = some ⟨-46983157695547612727741732862977486767,6598296926496748841562563720384740977⟩ := by decide +kernel
theorem chunk066_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 48 12 = some ⟨-51712849599112747262138553363863547234,-24662014097692288233502641235607974944⟩ := by decide +kernel

theorem row066 : row 66 = some (R 66) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk066_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 36 12 12 chunk066_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 24 12 24 chunk066_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 12 12 36 chunk066_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 0 12 48 chunk066_00 h01
  exact h00
theorem chunk067_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 0 12 = some ⟨-8218391055060938813389961350079963650,53460608910660173769865099526526280430⟩ := by decide +kernel
theorem chunk067_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 12 12 = some ⟨14213979947278720456732830319368559696,169024739703523156044032812792982170934⟩ := by decide +kernel
theorem chunk067_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 24 12 = some ⟨14730783802860263048062659332086490307,135255097443290594865161888283770403618⟩ := by decide +kernel
theorem chunk067_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 36 12 = some ⟨-38773063060166017836727297500823670644,16341325917312942759708479062569818856⟩ := by decide +kernel
theorem chunk067_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 48 12 = some ⟨-50735464594249951555126082142433850108,-23097415141673343568390239227341721439⟩ := by decide +kernel

theorem row067 : row 67 = some (R 67) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk067_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 36 12 12 chunk067_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 24 12 24 chunk067_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 12 12 36 chunk067_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 0 12 48 chunk067_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
