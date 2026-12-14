import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 0 12 = some ⟨4200345381205180763285570439203512420,12308004885203141420316809077031932189⟩ := by decide +kernel
theorem chunk024_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 12 12 = some ⟨28808183843506835027567076519845112794,57980080152645960188996674728714358840⟩ := by decide +kernel
theorem chunk024_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 24 12 = some ⟨57828071151095807676376694855224512663,94860704797551428538232274647294545963⟩ := by decide +kernel
theorem chunk024_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 36 12 = some ⟨69511901955591701219096988734274357226,98704174145118110152729892465993938149⟩ := by decide +kernel
theorem chunk024_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 48 12 = some ⟨58703763308404858639661523834465505484,81764696221948785834563160727519328104⟩ := by decide +kernel
theorem chunk024_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 60 12 = some ⟨39094160937469477563100483460400401260,56267693535328265814221993438256558600⟩ := by decide +kernel
theorem chunk024_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 72 12 = some ⟨21720940999751970927842325234855713926,32889222960652128250903161101327087495⟩ := by decide +kernel
theorem chunk024_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 84 12 = some ⟨10280199684002012936731150387650304309,16618151543721589508543906717855984523⟩ := by decide +kernel
theorem chunk024_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 96 12 = some ⟨4206413470472448789007591734267484400,7307727366169812627363942899916282629⟩ := by decide +kernel
theorem chunk024_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 108 12 = some ⟨1501345670628313467842741790536943693,2816956913153845018107078370563589491⟩ := by decide +kernel
theorem chunk024_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 120 12 = some ⟨469941429087994198398685960120558946,955507589624453510336741997726110617⟩ := by decide +kernel
theorem chunk024_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 132 12 = some ⟨129589772963420673420313322687533780,285705394029649881145442573563487154⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk024_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 120 12 12 chunk024_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 108 12 24 chunk024_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 96 12 36 chunk024_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 84 12 48 chunk024_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 72 12 60 chunk024_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 60 12 72 chunk024_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 48 12 84 chunk024_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 36 12 96 chunk024_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 24 12 108 chunk024_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 12 12 120 chunk024_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 24 0 12 132 chunk024_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
