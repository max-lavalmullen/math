import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 0 12 = some ⟨-27813143252415261421288104164698984880,-5101844092758427972000393932742380839⟩ := by decide +kernel
theorem chunk050_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 12 12 = some ⟨-98522252829808792337809725804777941759,-34552410873350477384528390454228127638⟩ := by decide +kernel
theorem chunk050_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 24 12 = some ⟨-108693501068669053848438686204767170999,-48555292558061938887381388244963647348⟩ := by decide +kernel
theorem chunk050_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 36 12 = some ⟨-65069679169724942968891984618560791401,-29989576695239465118093657215523676567⟩ := by decide +kernel
theorem chunk050_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 48 12 = some ⟨-21580047707015239202986371513432462479,-7782094721442768848804468223564148807⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk050_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 36 12 12 chunk050_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 24 12 24 chunk050_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 12 12 36 chunk050_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 50 0 12 48 chunk050_00 h01
  exact h00
theorem chunk051_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 0 12 = some ⟨-28893031143785432288121483220307316205,-5643430396112769583797564822295225825⟩ := by decide +kernel
theorem chunk051_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 12 12 = some ⟨-102538555042995909003919484776484258671,-36875687941384515504397971138784553773⟩ := by decide +kernel
theorem chunk051_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 24 12 = some ⟨-114079582662145406629117080511554054749,-51766813877908251973059221594462364270⟩ := by decide +kernel
theorem chunk051_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 36 12 = some ⟨-69408188924946515832783072213423105561,-32565134625384530077892582772672196929⟩ := by decide +kernel
theorem chunk051_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 48 12 = some ⟨-23910659636432263610329025375350563654,-9197460005658337073292848561885151566⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk051_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 36 12 12 chunk051_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 24 12 24 chunk051_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 12 12 36 chunk051_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 51 0 12 48 chunk051_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
