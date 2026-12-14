import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 0 12 = some ⟨-252359592773310919907631897810641214875,1307572394828571175430234735946908433⟩ := by decide +kernel
theorem chunk016_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 12 12 = some ⟨-260719646924799494640523776788586082008,-45676561610354950048458450673997975552⟩ := by decide +kernel
theorem chunk016_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 24 12 = some ⟨-23309880794146184935317814308595950069,-2371572680532139611826969661211681868⟩ := by decide +kernel
theorem chunk016_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 36 12 = some ⟨-291637062846603047694184513832659311,-13774679483714123641991776936751508⟩ := by decide +kernel
theorem chunk016_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 48 12 = some ⟨-932441380725616941728930501111216,-20167235473632820109620317229907⟩ := by decide +kernel
theorem chunk016_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 60 12 = some ⟨-984789796805627965797820557675,-8453382990528912106015857902⟩ := by decide +kernel
theorem chunk016_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 72 12 = some ⟨-365635204169485401622202497,-939492364601088292715354⟩ := by decide +kernel
theorem chunk016_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 84 12 = some ⟨-49743831391643885590755,-8332680259401219886⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk016_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 72 12 12 chunk016_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 60 12 24 chunk016_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 48 12 36 chunk016_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 36 12 48 chunk016_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 24 12 60 chunk016_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 12 12 72 chunk016_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 16 0 12 84 chunk016_00 h01
  exact h00
theorem chunk017_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 0 12 = some ⟨-285018276188147110045152809262698942295,10287504515078587283970087557727245221⟩ := by decide +kernel
theorem chunk017_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 12 12 = some ⟨-284347153206714512173332118664077736484,-49984133680158457166348589500480666247⟩ := by decide +kernel
theorem chunk017_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 24 12 = some ⟨-23833231815139525649559570519306539403,-2576201197463846476681371701333424282⟩ := by decide +kernel
theorem chunk017_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 36 12 = some ⟨-258516517979772031664756909998622545,-13816887220741546112415638807248603⟩ := by decide +kernel
theorem chunk017_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 48 12 = some ⟨-691922638003319034208323837507544,-17781899497403867993681513264138⟩ := by decide +kernel
theorem chunk017_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 60 12 = some ⟨-623122852243537799573274607805,-7051116160064576314571842772⟩ := by decide +kernel
theorem chunk017_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 72 12 = some ⟨-200874745690400018761688584,-815698347483741693435330⟩ := by decide +kernel
theorem chunk017_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 84 12 = some ⟨-23058862671152381665497,-23604995512640411171⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk017_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 72 12 12 chunk017_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 60 12 24 chunk017_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 48 12 36 chunk017_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 36 12 48 chunk017_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 24 12 60 chunk017_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 12 12 72 chunk017_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 17 0 12 84 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
