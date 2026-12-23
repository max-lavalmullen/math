import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk062_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 0 12 = some ⟨-32677037036548637921382184781694558646,-8046686722002654754279197572560196979⟩ := by decide +kernel
theorem chunk062_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 12 12 = some ⟨-119850740946982700701997257861241691716,-47069423495638805511878166263412471217⟩ := by decide +kernel
theorem chunk062_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 24 12 = some ⟨-153616919690667235077487406423370574383,-70580510057857869181717689817509319409⟩ := by decide +kernel
theorem chunk062_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 36 12 = some ⟨-114544105774672256582954852720650869740,-53743850744823667660721692177474832370⟩ := by decide +kernel
theorem chunk062_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 48 12 = some ⟨-51112013667739146543398260833895313024,-22748457509440429521983948772422862568⟩ := by decide +kernel

theorem row062 : row 62 = some (R 62) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk062_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 36 12 12 chunk062_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 24 12 24 chunk062_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 12 12 36 chunk062_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 0 12 48 chunk062_00 h01
  exact h00
theorem chunk063_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 0 12 = some ⟨-32200509283566752450317155197589035395,-7950058391766663598063663049723286687⟩ := by decide +kernel
theorem chunk063_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 12 12 = some ⟨-118728552774305401215104968690672444824,-46663880721549826777874864723541699964⟩ := by decide +kernel
theorem chunk063_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 24 12 = some ⟨-154767026066232796201948569626934412034,-70900097641718673729952569385325037401⟩ := by decide +kernel
theorem chunk063_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 36 12 = some ⟨-117752212187383679240091943264445013055,-55059706052733398974088002319952997579⟩ := by decide +kernel
theorem chunk063_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 48 12 = some ⟨-53455035157451524150445179385586583692,-23826500691124937939387708369235202484⟩ := by decide +kernel

theorem row063 : row 63 = some (R 63) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk063_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 36 12 12 chunk063_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 24 12 24 chunk063_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 12 12 36 chunk063_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 0 12 48 chunk063_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
