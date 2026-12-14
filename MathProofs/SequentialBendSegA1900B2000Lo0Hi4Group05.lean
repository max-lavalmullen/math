import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 0 12 = some ⟨-2151219341261769846150288930807018856,12437095612396398952175553869346341277⟩ := by decide +kernel
theorem chunk010_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 12 12 = some ⟨-2826909983485249923164258954254451762,35424838383021991264232036974627071456⟩ := by decide +kernel
theorem chunk010_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 24 12 = some ⟨-11875769572338539386105896924367542386,29509133262111870902849146274416244371⟩ := by decide +kernel
theorem chunk010_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 36 12 = some ⟨-8106423354910940758886729303805389052,12410615797088307232889091191604122022⟩ := by decide +kernel
theorem chunk010_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 48 12 = some ⟨-1713186286293372525395145703873221401,2811370958629146620136626936683041741⟩ := by decide +kernel
theorem chunk010_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 60 12 = some ⟨-167510772671067095116783238512576279,349528853311433672175611166280126311⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk010_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 48 12 12 chunk010_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 36 12 24 chunk010_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 24 12 36 chunk010_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 12 12 48 chunk010_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 0 12 60 chunk010_00 h01
  exact h00
theorem chunk011_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 0 12 = some ⟨-5260873092427303504729447056311798147,14269889469271845832681842191860498062⟩ := by decide +kernel
theorem chunk011_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 12 12 = some ⟨-11589978589509392545185787077063968133,35565731923617067224815185717840507497⟩ := by decide +kernel
theorem chunk011_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 24 12 = some ⟨-19657988342105500673439389777422642623,28271341312709668837576287786996388173⟩ := by decide +kernel
theorem chunk011_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 36 12 = some ⟨-9764170703695062515360919069929899756,12469736545803662302206943449332489962⟩ := by decide +kernel
theorem chunk011_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 48 12 = some ⟨-1727399471751322340583462783636005507,2770970026384344741521162161870394647⟩ := by decide +kernel
theorem chunk011_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 60 12 = some ⟨-143355649460151592038927320859822220,334288432099771182171581240990830931⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk011_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 48 12 12 chunk011_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 36 12 24 chunk011_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 24 12 36 chunk011_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 12 12 48 chunk011_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 0 12 60 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
