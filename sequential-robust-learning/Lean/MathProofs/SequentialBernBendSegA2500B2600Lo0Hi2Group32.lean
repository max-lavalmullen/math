import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk064_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 0 12 = some ⟨-17196623878489419810724442430154148217,40383628721241375778699705490098000874⟩ := by decide +kernel
theorem chunk064_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 12 12 = some ⟨-22900186965854375959137020130341453077,117628853042206350431567874275626755552⟩ := by decide +kernel
theorem chunk064_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 24 12 = some ⟨-26622571861155415754432452255985270044,77668640601775728999536712660383329460⟩ := by decide +kernel
theorem chunk064_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 36 12 = some ⟨-61339961938941666792664676638298226974,-9743387912849066656444656442172162711⟩ := by decide +kernel
theorem chunk064_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 48 12 = some ⟨-52586006614525912802951780633304781977,-27158056667946993269670269508470670716⟩ := by decide +kernel

theorem row064 : row 64 = some (R 64) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk064_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 36 12 12 chunk064_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 24 12 24 chunk064_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 12 12 36 chunk064_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 0 12 48 chunk064_00 h01
  exact h00
theorem chunk065_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 0 12 = some ⟨-14258311574047543804524537402590674910,44699707401390539131652838923411755235⟩ := by decide +kernel
theorem chunk065_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 12 12 = some ⟨-9333974424749974497295220687089439768,134744957689174991238670292588576912604⟩ := by decide +kernel
theorem chunk065_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 24 12 = some ⟨-11729074385185972217118451715769893853,96256383849682370781620542118778853394⟩ := by decide +kernel
theorem chunk065_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 36 12 = some ⟨-54524214201375791335197372192313848787,-2122245926018327147042892072018314810⟩ := by decide +kernel
theorem chunk065_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 48 12 = some ⟨-52386507426418488367863092858032415771,-25984110586758125324579488927172575899⟩ := by decide +kernel

theorem row065 : row 65 = some (R 65) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk065_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 36 12 12 chunk065_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 24 12 24 chunk065_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 12 12 36 chunk065_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 0 12 48 chunk065_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
