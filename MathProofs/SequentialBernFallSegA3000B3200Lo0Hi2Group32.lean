import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk064_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 0 12 = some ⟨-31628231693407409918770816389221708661,-7846361171900130471049596839409891507⟩ := by decide +kernel
theorem chunk064_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 12 12 = some ⟨-117458572276855530399090880085531344276,-45960865697869800666847812492443766959⟩ := by decide +kernel
theorem chunk064_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 24 12 = some ⟨-155846173704123592786624148516019077322,-70687529907524546208395183768646526513⟩ := by decide +kernel
theorem chunk064_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 36 12 = some ⟨-121002509288067208595595372620167673964,-56023487645491723470653662769597428150⟩ := by decide +kernel
theorem chunk064_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 48 12 = some ⟨-55975398342807938071007708435233689056,-24693279140302630288332101434349689426⟩ := by decide +kernel

theorem row064 : row 64 = some (R 64) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk064_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 36 12 12 chunk064_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 24 12 24 chunk064_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 12 12 36 chunk064_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 64 0 12 48 chunk064_00 h01
  exact h00
theorem chunk065_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 0 12 = some ⟨-31021571367655336643299181628811706656,-7663484200809713003694284329697811208⟩ := by decide +kernel
theorem chunk065_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 12 12 = some ⟨-115708005433171953263419407244430217284,-45029944751286460653134170035629814021⟩ := by decide +kernel
theorem chunk065_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 24 12 = some ⟨-156286443292384735588184199497364001113,-70213052136387901520582749278465326583⟩ := by decide +kernel
theorem chunk065_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 36 12 = some ⟨-123911466608086560400037963984638269267,-56633000223338374403192062749118619112⟩ := by decide +kernel
theorem chunk065_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 48 12 = some ⟨-58459559205384779146247509608558070110,-25491831364896170160525549538535777750⟩ := by decide +kernel

theorem row065 : row 65 = some (R 65) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk065_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 36 12 12 chunk065_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 24 12 24 chunk065_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 12 12 36 chunk065_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 65 0 12 48 chunk065_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
