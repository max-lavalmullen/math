import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 0 12 = some ⟨0,151180647642162205222625016646376439⟩ := by decide +kernel
theorem chunk000_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 12 12 = some ⟨0,538537714780686345388468535210474967⟩ := by decide +kernel
theorem chunk000_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 24 12 = some ⟨0,454471040937625630947762678705979293⟩ := by decide +kernel
theorem chunk000_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 36 12 = some ⟨0,152311258900534278255351951659569964⟩ := by decide +kernel
theorem chunk000_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 48 12 = some ⟨0,23408930328667777368265419120743766⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk000_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 36 12 12 chunk000_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 24 12 24 chunk000_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 12 12 36 chunk000_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 0 0 12 48 chunk000_00 h01
  exact h00
theorem chunk001_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 0 12 = some ⟨8782505676273243167434907706255048,897766065008346971845370398543167731⟩ := by decide +kernel
theorem chunk001_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 12 12 = some ⟨47728379039462842033851971426096853,3133931162144927831075443674756691852⟩ := by decide +kernel
theorem chunk001_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 24 12 = some ⟨39352273689276406628495798211343973,2504924614932661312721267399817785841⟩ := by decide +kernel
theorem chunk001_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 36 12 = some ⟨12278518698545739292345294478438289,780634699744713383737538383076963304⟩ := by decide +kernel
theorem chunk001_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 48 12 = some ⟨1669393245928740845480569328257202,110041082717473223069446716983446766⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk001_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 36 12 12 chunk001_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 24 12 24 chunk001_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 12 12 36 chunk001_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 1 0 12 48 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
