import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk060_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 0 12 = some ⟨-33255831730515632917587655576692232465,-8045400379726583190445505353132886061⟩ := by decide +kernel
theorem chunk060_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 12 12 = some ⟨-120645341936005325177912772291589840102,-47491874689290242419054509841842767018⟩ := by decide +kernel
theorem chunk060_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 24 12 = some ⟨-149703454308460226441464570247773172289,-69698388006343877402328808025460719494⟩ := by decide +kernel
theorem chunk060_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 36 12 = some ⟨-107410822534465820188669776185143246273,-51233629831273307382389340726213642395⟩ := by decide +kernel
theorem chunk060_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 48 12 = some ⟨-46170651438830191669814427988601497984,-20690188822031328671810655205093098533⟩ := by decide +kernel

theorem row060 : row 60 = some (R 60) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk060_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 36 12 12 chunk060_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 24 12 24 chunk060_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 12 12 36 chunk060_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 0 12 48 chunk060_00 h01
  exact h00
theorem chunk061_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 0 12 = some ⟨-33078914016018173112181091758545447166,-8071121652607497209746656415875836379⟩ := by decide +kernel
theorem chunk061_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 12 12 = some ⟨-120500342727055763469142454581430925639,-47432165433272405731300205187983952145⟩ := by decide +kernel
theorem chunk061_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 24 12 = some ⟨-151825138577612066633772788799195157577,-70399999340142359015545388177901682794⟩ := by decide +kernel
theorem chunk061_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 36 12 = some ⟨-111048342540555038924831344849120437291,-52726696729779982275392491785074253400⟩ := by decide +kernel
theorem chunk061_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 48 12 = some ⟨-48615070409725926994131854292719560025,-21832580183297972041961668775825364952⟩ := by decide +kernel

theorem row061 : row 61 = some (R 61) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk061_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 36 12 12 chunk061_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 24 12 24 chunk061_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 12 12 36 chunk061_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 0 12 48 chunk061_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
