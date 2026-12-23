import MathProofs.SequentialBernFallSegA200B200Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk060_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 60 0 12 = some ⟨-249543961569858940205636356227922973987,-195758397282535442096738823522259493592⟩ := by decide +kernel
theorem chunk060_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 60 12 12 = some ⟨-133183971175142315902271181719504171882,-106341051153845919182827996959457501882⟩ := by decide +kernel
theorem chunk060_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 60 24 12 = some ⟨-58829023770035001618713529009074145056,-47287953384751847817454523492510560633⟩ := by decide +kernel

theorem row060 : row 60 = some (R 60) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk060_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 60 12 12 12 chunk060_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 60 0 12 24 chunk060_00 h01
  exact h00
theorem chunk061_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 61 0 12 = some ⟨-253018837701410874780151537602702409596,-198891344813007492308192084490234944245⟩ := by decide +kernel
theorem chunk061_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 61 12 12 = some ⟨-135252382387959962229821736847177935528,-108074711474993933355761925916601335805⟩ := by decide +kernel
theorem chunk061_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 61 24 12 = some ⟨-59513319818327316715177341488151000619,-47936924221471785268837723175333494511⟩ := by decide +kernel

theorem row061 : row 61 = some (R 61) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk061_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 61 12 12 12 chunk061_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 61 0 12 24 chunk061_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
