import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 34 0 12 = some ⟨-40977495995924576655372231592530901250,85878831575099753271655498407926507326⟩ := by decide +kernel
theorem chunk034_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 34 12 12 = some ⟨-64933310975481954091665556647146723371,178958565369391498138512599830594945210⟩ := by decide +kernel
theorem chunk034_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 34 24 12 = some ⟨-98265000873255940955226154215448353354,29683618169395603967790013036820886211⟩ := by decide +kernel
theorem chunk034_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 34 36 12 = some ⟨-87824336735388507774123145106139633689,-31631389083875262444988480188122437815⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk034_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 34 24 12 12 chunk034_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 34 12 12 24 chunk034_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 34 0 12 36 chunk034_00 h01
  exact h00
theorem chunk035_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 35 0 12 = some ⟨-30489421998713433583158551486590729883,103179573768562845619516496358906739454⟩ := by decide +kernel
theorem chunk035_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 35 12 12 = some ⟨-25198245343409380146749944855235764451,231139689821412041374969671584172459397⟩ := by decide +kernel
theorem chunk035_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 35 24 12 = some ⟨-71873193374911250414877733620138656825,63621461280030311032148195520341785359⟩ := by decide +kernel
theorem chunk035_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 35 36 12 = some ⟨-87565833897503100738621914930862438181,-28362873289758600616756671841915701187⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk035_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 35 24 12 12 chunk035_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 35 12 12 24 chunk035_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 35 0 12 36 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
