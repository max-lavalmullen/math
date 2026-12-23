import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk015_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 0 12 = some ⟨1502692613566789609740861481892489820,4749677625805933837064335012723179803⟩ := by decide +kernel
theorem chunk015_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 12 12 = some ⟨10711002770589892663391762337470335223,23932383164961973480452081278614352692⟩ := by decide +kernel
theorem chunk015_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 24 12 = some ⟨23153886714106047258440681679547042291,44260339989843201771050425113807721194⟩ := by decide +kernel
theorem chunk015_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 36 12 = some ⟨29342156540566257165191999577017046536,53353974227307242237965983050601656595⟩ := by decide +kernel
theorem chunk015_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 48 12 = some ⟨27278037165361238883591435020139081657,48323035417985339965525449038734729788⟩ := by decide +kernel
theorem chunk015_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 60 12 = some ⟨20143116356256073090380525942766714456,35272243150973576585514484201706550387⟩ := by decide +kernel
theorem chunk015_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 72 12 = some ⟨12257022107590993885903893358888695642,21615167470885977957710325104493070255⟩ := by decide +kernel
theorem chunk015_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 84 12 = some ⟨6327095380107456997578122144185363446,11357470764157254083305999692234475892⟩ := by decide +kernel
theorem chunk015_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 96 12 = some ⟨2798551456810737205905761415329934626,5192612137230614578155417988904939916⟩ := by decide +kernel
theorem chunk015_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 108 12 = some ⟨1079295701819022225966839359752836554,2084112548213199473785754430449410905⟩ := by decide +kernel
theorem chunk015_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 120 12 = some ⟨363891059525468751816914834073697137,736321291513168292280869676518261088⟩ := by decide +kernel
theorem chunk015_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 132 12 = some ⟨107675445885938186087876486562783310,229854455137697670311785074784160969⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk015_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 120 12 12 chunk015_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 108 12 24 chunk015_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 96 12 36 chunk015_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 84 12 48 chunk015_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 72 12 60 chunk015_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 60 12 72 chunk015_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 48 12 84 chunk015_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 36 12 96 chunk015_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 24 12 108 chunk015_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 12 12 120 chunk015_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 15 0 12 132 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
