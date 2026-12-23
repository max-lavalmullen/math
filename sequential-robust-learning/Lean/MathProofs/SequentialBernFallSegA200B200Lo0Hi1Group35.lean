import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk070_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 70 0 12 = some ⟨-3591929015811253733597774350886368713,6808920290409879915904846024465760069⟩ := by decide +kernel
theorem chunk070_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 70 12 12 = some ⟨-26634191621828240317873446075010592990,11798608793503068826197387679840487361⟩ := by decide +kernel
theorem chunk070_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 70 24 12 = some ⟨-119656734894998090077349498294333736987,-42485957477686013468787845127316089276⟩ := by decide +kernel

theorem row070 : row 70 = some (R 70) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk070_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 70 12 12 12 chunk070_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 70 0 12 24 chunk070_00 h01
  exact h00
theorem chunk071_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 71 0 12 = some ⟨-2082111635679458831773228157682556141,8172608230221363240328439708484592797⟩ := by decide +kernel
theorem chunk071_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 71 12 12 = some ⟨-18693605880065982317686595011279180771,19530252351531037272303583379342453932⟩ := by decide +kernel
theorem chunk071_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 71 24 12 = some ⟨-106839306924557220476408019479679813852,-30349866455608527079683884296668207258⟩ := by decide +kernel

theorem row071 : row 71 = some (R 71) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk071_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 71 12 12 12 chunk071_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 71 0 12 24 chunk071_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
