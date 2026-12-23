import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk068_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 0 12 = some ⟨-28418155979752999609928859426959301282,-7021215766967713592834764805738538757⟩ := by decide +kernel
theorem chunk068_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 12 12 = some ⟨-108583334957807442217639400013691142749,-41519941047001250025331555271710693708⟩ := by decide +kernel
theorem chunk068_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 24 12 = some ⟨-155351133767590648075316076697932877872,-67938170958021525696959562950641775990⟩ := by decide +kernel
theorem chunk068_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 36 12 = some ⟨-131407261165585158449103587392796749211,-58307710082961849243610531339022803810⟩ := by decide +kernel
theorem chunk068_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 48 12 = some ⟨-65161535214994996339489307502951562832,-27870290158387720566990153389589262163⟩ := by decide +kernel

theorem row068 : row 68 = some (R 68) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk068_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 36 12 12 chunk068_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 24 12 24 chunk068_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 12 12 36 chunk068_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 0 12 48 chunk068_00 h01
  exact h00
theorem chunk069_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 0 12 = some ⟨-27390739913853048025895259272663588664,-6754027517118415457549301928301193598⟩ := by decide +kernel
theorem chunk069_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 12 12 = some ⟨-105495187866227370485995263206999312318,-40051640855177068217510530420870920023⟩ := by decide +kernel
theorem chunk069_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 24 12 = some ⟨-153925793166305858547268501563319495014,-66683008295671812955486961527315285390⟩ := by decide +kernel
theorem chunk069_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 36 12 = some ⟨-132924615923156908370934572616512406362,-58371153576965962250661132348765558091⟩ := by decide +kernel
theorem chunk069_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 48 12 = some ⟨-67054676186813286734021213838300932180,-28407158107714793974169192775321471891⟩ := by decide +kernel

theorem row069 : row 69 = some (R 69) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk069_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 36 12 12 chunk069_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 24 12 24 chunk069_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 12 12 36 chunk069_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 0 12 48 chunk069_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
