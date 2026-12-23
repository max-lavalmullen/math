import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 0 12 = some ⟨-284766427973300068370445975367,11586306647460466162179709566895257⟩ := by decide +kernel
theorem chunk000_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 12 12 = some ⟨0,57166715878050259631885804271049681⟩ := by decide +kernel
theorem chunk000_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 24 12 = some ⟨0,84694771294441084030456030964117237⟩ := by decide +kernel
theorem chunk000_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 36 12 = some ⟨0,66556864350960424189764309864584138⟩ := by decide +kernel
theorem chunk000_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 48 12 = some ⟨0,32475006166035205364334865438388644⟩ := by decide +kernel
theorem chunk000_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 60 12 = some ⟨0,10455638208872807980936552110248595⟩ := by decide +kernel
theorem chunk000_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 72 12 = some ⟨0,2295672394942548918921464270884353⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk000_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 60 12 12 chunk000_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 48 12 24 chunk000_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 36 12 36 chunk000_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 24 12 48 chunk000_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 12 12 60 chunk000_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 0 12 72 chunk000_00 h01
  exact h00
theorem chunk001_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 0 12 = some ⟨7666274358373827208425227326013039,91993173805705746407712391828123718⟩ := by decide +kernel
theorem chunk001_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 12 12 = some ⟨39684253545795032274068161006207340,451934461727276087915728349687743264⟩ := by decide +kernel
theorem chunk001_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 24 12 = some ⟨53666429000322643257478569673178222,664410937723341626358033687964848102⟩ := by decide +kernel
theorem chunk001_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 36 12 = some ⟨36791386915833453573602465720593812,517190874311073080651429607752825736⟩ := by decide +kernel
theorem chunk001_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 48 12 = some ⟨15054644566211494245660723047652460,250629217556085818187635651904091788⟩ := by decide +kernel
theorem chunk001_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 60 12 = some ⟨3963893755014735277899171548232568,79977407233499205226930963937104453⟩ := by decide +kernel
theorem chunk001_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 72 12 = some ⟨697307780253126142841779182536576,17325039189857837132942916336249193⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk001_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 60 12 12 chunk001_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 48 12 24 chunk001_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 36 12 36 chunk001_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 24 12 48 chunk001_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 12 12 60 chunk001_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 0 12 72 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
