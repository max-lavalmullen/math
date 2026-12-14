import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 14 0 12 = some ⟨-1538927015520136935875133643395606347,3825655116966571473540668395948699747⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 14 12 12 = some ⟨-6166103694912713280243888925487744176,11413942137683128439904772956810824118⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 14 24 12 = some ⟨-10844071322653848700590958359495534013,9688054404170605714571750470649160193⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 14 36 12 = some ⟨-6933312946573282342436588408115813713,4732757115308556381709535267474810317⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk014_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 14 24 12 12 chunk014_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 14 12 12 24 chunk014_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 14 0 12 36 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 15 0 12 = some ⟨-2863489981026491689926683980718348813,4031632141688228805722858018545576756⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 15 12 12 = some ⟨-11566279705094257946959584775052901102,10393736022765548707053588010262532680⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 15 24 12 = some ⟨-17105805590529089370148022091973775792,7266396011174253154100411498244779700⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 15 36 12 = some ⟨-9852337573936352951566327411613366775,3171214424965874072751597628582778036⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk015_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 15 24 12 12 chunk015_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 15 12 12 24 chunk015_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 15 0 12 36 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
