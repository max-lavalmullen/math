import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 0 12 = some ⟨27896504268996658110632624703938170882,95447704555970701129566447984746015417⟩ := by decide +kernel
theorem chunk008_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 12 12 = some ⟨21274136363850391456049866705829658502,53497020219960343469075296010035191618⟩ := by decide +kernel
theorem chunk008_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 24 12 = some ⟨593742787349529550804471597425392320,3375334890403584354199709371712495189⟩ := by decide +kernel
theorem chunk008_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 36 12 = some ⟨1501739639987093924510155098294985,22404009849382873196390813830396705⟩ := by decide +kernel
theorem chunk008_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 48 12 = some ⟨391852152382372536863429347536,15565296176460828999107985908248⟩ := by decide +kernel
theorem chunk008_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 60 12 = some ⟨10508505283692556114815159,1109790057552127003538842528⟩ := by decide +kernel
theorem chunk008_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 72 12 = some ⟨29842382556084240851,8485275565579571680255⟩ := by decide +kernel
theorem chunk008_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 84 12 = some ⟨9004103510813,6795067201202596⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk008_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 72 12 12 chunk008_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 60 12 24 chunk008_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 48 12 36 chunk008_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 36 12 48 chunk008_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 24 12 60 chunk008_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 12 12 72 chunk008_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 8 0 12 84 chunk008_00 h01
  exact h00
theorem chunk009_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 0 12 = some ⟨29885172198413895079447190030205534379,102678256892059901463482003165186452269⟩ := by decide +kernel
theorem chunk009_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 12 12 = some ⟨23855754835299740369840335130980983958,54967697754568743767953423940934792291⟩ := by decide +kernel
theorem chunk009_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 24 12 = some ⟨665043546211179887414461305346553008,3667782559269012964104889958092068960⟩ := by decide +kernel
theorem chunk009_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 36 12 = some ⟨1665604133496833777699123156353334,25445854275986090487653392848517326⟩ := by decide +kernel
theorem chunk009_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 48 12 = some ⟨431994689646641472159501198143,18411736844120899890077109541581⟩ := by decide +kernel
theorem chunk009_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 60 12 = some ⟨11452522129811918238547402,1355715544684058771539014334⟩ := by decide +kernel
theorem chunk009_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 72 12 = some ⟨33245126636186692872,10597520368217876235704⟩ := by decide +kernel
theorem chunk009_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 84 12 = some ⟨10160601952936,9127482906066585⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk009_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 72 12 12 chunk009_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 60 12 24 chunk009_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 48 12 36 chunk009_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 36 12 48 chunk009_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 24 12 60 chunk009_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 12 12 72 chunk009_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 9 0 12 84 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
