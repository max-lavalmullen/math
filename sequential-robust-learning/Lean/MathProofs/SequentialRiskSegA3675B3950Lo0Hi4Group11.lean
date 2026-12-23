import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 0 12 = some ⟨18200619141857161573606992382197901493,50022516551328231167637504940011666961⟩ := by decide +kernel
theorem chunk022_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 12 12 = some ⟨71710927057016282477292164189973561617,119013004642952402228827264858876829051⟩ := by decide +kernel
theorem chunk022_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 24 12 = some ⟨56603959959684353729557003819979997014,79241762549740782926474605327149508069⟩ := by decide +kernel
theorem chunk022_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 36 12 = some ⟨18211959524611870402590611259195192730,30002105919151508166406440212204733987⟩ := by decide +kernel
theorem chunk022_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 48 12 = some ⟨3199554275588581145941650109791900218,6553832817514075381670664411708180212⟩ := by decide +kernel
theorem chunk022_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 60 12 = some ⟨331734060131276298229140821841940134,848747530158970511898031381615361108⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk022_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 48 12 12 chunk022_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 36 12 24 chunk022_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 24 12 36 chunk022_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 12 12 48 chunk022_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 22 0 12 60 chunk022_00 h01
  exact h00
theorem chunk023_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 0 12 = some ⟨18729027775592104343768780830921205322,51271245458858682004402971241904822393⟩ := by decide +kernel
theorem chunk023_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 12 12 = some ⟨72447352891410844728587539666014711122,120704955956066383058650594762995056698⟩ := by decide +kernel
theorem chunk023_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 24 12 = some ⟨57170114416600563807652144124571544313,79755554445736862840620133341764864977⟩ := by decide +kernel
theorem chunk023_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 36 12 = some ⟨18355205658098091543119533463807245929,30079171391014806700343006672875445771⟩ := by decide +kernel
theorem chunk023_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 48 12 = some ⟨3192349792352371673048238151715824223,6546795896159032449279397999414325484⟩ := by decide +kernel
theorem chunk023_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 60 12 = some ⟨327514922455698747158648109001481267,841632650835521002871751762062876025⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk023_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 48 12 12 chunk023_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 36 12 24 chunk023_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 24 12 36 chunk023_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 12 12 48 chunk023_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 23 0 12 60 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
