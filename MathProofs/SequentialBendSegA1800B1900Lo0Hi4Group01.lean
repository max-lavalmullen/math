import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 0 12 = some ⟨68016408519393915227014959931551791,407502149851659092962800696695270370⟩ := by decide +kernel
theorem chunk002_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 12 12 = some ⟨325953141559775167675147965173445599,1829462649749807145074878471296598724⟩ := by decide +kernel
theorem chunk002_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 24 12 = some ⟨336364775711717379548314252091654370,2270235594585420467611191834572796304⟩ := by decide +kernel
theorem chunk002_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 36 12 = some ⟨136723053009018500026785753842956928,1337411132272246474166086339385037299⟩ := by decide +kernel
theorem chunk002_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 48 12 = some ⟨27363522373740030907223444823525497,435041566070100015543450320114383774⟩ := by decide +kernel
theorem chunk002_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 60 12 = some ⟨2734261848330145042058671377260283,82626509365657359264274690561186941⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk002_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 48 12 12 chunk002_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 36 12 24 chunk002_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 24 12 36 chunk002_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 12 12 48 chunk002_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 0 12 60 chunk002_00 h01
  exact h00
theorem chunk003_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 0 12 = some ⟨211948483155168216265025847694929200,946956245573938137437057575560829231⟩ := by decide +kernel
theorem chunk003_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 12 12 = some ⟨1001399199819914228030152104142553015,4203382008618067837066880840424818789⟩ := by decide +kernel
theorem chunk003_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 24 12 = some ⟨937287302475778975463070460623909247,5171568643053843583273599172051838165⟩ := by decide +kernel
theorem chunk003_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 36 12 = some ⟨322743123356641518169663532979682698,2977065075541828694438516492804107001⟩ := by decide +kernel
theorem chunk003_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 48 12 = some ⟨49471627919741603890567703088059212,927492547642222803436049472996554699⟩ := by decide +kernel
theorem chunk003_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 60 12 = some ⟨1698690447510256151467204341242947,165717063404900080949779452414572098⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk003_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 48 12 12 chunk003_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 36 12 24 chunk003_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 24 12 36 chunk003_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 12 12 48 chunk003_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 0 12 60 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
