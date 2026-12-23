import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 0 12 = some ⟨270887470235290630457867624764523653,817495144856938309505152665284198199⟩ := by decide +kernel
theorem chunk008_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 12 12 = some ⟨1792747919921256770811448778702094229,4349787556100484385944477657232177274⟩ := by decide +kernel
theorem chunk008_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 24 12 = some ⟨3382789219922218211293720471455482333,8230961178451565388258130826822913708⟩ := by decide +kernel
theorem chunk008_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 36 12 = some ⟨3705190016266811885915117765501260823,9533667081539118413564120775520653174⟩ := by decide +kernel
theorem chunk008_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 48 12 = some ⟨2863778194765145493179090948424615351,7870696213841721438680827040630535858⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk008_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 36 12 12 chunk008_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 24 12 24 chunk008_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 12 12 36 chunk008_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 8 0 12 48 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 0 12 = some ⟨378862731337656043087918207562113188,1084735269196731982608375905498994856⟩ := by decide +kernel
theorem chunk009_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 12 12 = some ⟨2494548244500227095491875586287396571,5739267431807429805581329637077594477⟩ := by decide +kernel
theorem chunk009_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 24 12 = some ⟨4618879505657559518113042128229702143,10739718130051899278469860194437033561⟩ := by decide +kernel
theorem chunk009_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 36 12 = some ⟨4975489791823417524294452728211444174,12265142587147054321613771688649699916⟩ := by decide +kernel
theorem chunk009_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 48 12 = some ⟨3762247501984085818760469835425934805,9963099996408059168848870662510658892⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk009_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 36 12 12 chunk009_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 24 12 24 chunk009_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 12 12 36 chunk009_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 9 0 12 48 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
