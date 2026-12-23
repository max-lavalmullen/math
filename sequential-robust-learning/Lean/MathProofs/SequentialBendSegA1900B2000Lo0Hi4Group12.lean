import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 0 12 = some ⟨-208526959951151660581824228414233081170,1752148298393227092944952282937364973⟩ := by decide +kernel
theorem chunk024_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 12 12 = some ⟨-385540659687650051244101726304480439967,-100030635808100604007118025626815855015⟩ := by decide +kernel
theorem chunk024_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 24 12 = some ⟨-126557765971426867974162244287438209984,-40317329534444747149820036171995764658⟩ := by decide +kernel
theorem chunk024_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 36 12 = some ⟨-13675314820300753814367474754701560108,-351416830226275028520609994822826859⟩ := by decide +kernel
theorem chunk024_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 48 12 = some ⟨-183813038028153586291992041314541947,1117322736477297855499298886315002370⟩ := by decide +kernel
theorem chunk024_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 60 12 = some ⟨15907661245796395708578614616818157,131934614022033510026739710813002684⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk024_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 48 12 12 chunk024_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 36 12 24 chunk024_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 24 12 36 chunk024_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 12 12 48 chunk024_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 0 12 60 chunk024_00 h01
  exact h00
theorem chunk025_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 0 12 = some ⟨-230610956244226242407289179527844294029,6232529918378575354602898797427869508⟩ := by decide +kernel
theorem chunk025_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 12 12 = some ⟨-413786934744490472852773956177530226686,-104980777792997270600704775357711898298⟩ := by decide +kernel
theorem chunk025_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 24 12 = some ⟨-135091118226959526023322710970510035344,-46434915006842245134232324621528539196⟩ := by decide +kernel
theorem chunk025_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 36 12 = some ⟨-14499720966734048682810223185300238524,-1344590661357682413184860722498403581⟩ := by decide +kernel
theorem chunk025_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 48 12 = some ⟨-162545164367237954677800645339233547,988441174134336870601547892088900587⟩ := by decide +kernel
theorem chunk025_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 60 12 = some ⟨15523441585776375043126152871490370,121822979374006982424068527766467632⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk025_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 48 12 12 chunk025_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 36 12 24 chunk025_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 24 12 36 chunk025_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 12 12 48 chunk025_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 0 12 60 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
