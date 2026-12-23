import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 0 12 = some ⟨68277290281999348935700755950622870,164822710512760552114070920805632878⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 12 12 = some ⟨430473166188331329022681871257559949,906735454523112181007744484329161090⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 24 12 = some ⟨809988542561714418736915067214294958,1728598001500691332709303250978783831⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 36 12 = some ⟨898617453401057564906228435094495884,2014850852119397905024949636675435259⟩ := by decide +kernel
theorem chunk006_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 48 12 = some ⟨701281317794125470622688174657582567,1676429812761662398331099659040707497⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk006_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 36 12 12 chunk006_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 24 12 24 chunk006_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 12 12 36 chunk006_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 0 12 48 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 0 12 = some ⟨101817207073273702184213386115358279,240137066152006799008769225833007127⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 12 12 = some ⟨643568388643311870265248001994754838,1306423311738371811144898501391835015⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 24 12 = some ⟨1193536823214051927228244878458961775,2460853634950471166819136512477410437⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 36 12 = some ⟨1289460767653594927339077919789047722,2812730938494682250172501513124574693⟩ := by decide +kernel
theorem chunk007_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 48 12 = some ⟨978138496690997154845324909590234886,2289245761443602368568628334691519286⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk007_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 36 12 12 chunk007_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 24 12 24 chunk007_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 12 12 36 chunk007_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 0 12 48 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
