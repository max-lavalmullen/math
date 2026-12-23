import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 34 0 12 = some ⟨-68669722470946427991396724333218228722,-7228165885728305351509778544845787560⟩ := by decide +kernel
theorem chunk034_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 34 12 12 = some ⟨-196064479292514875745773384228557500679,-48343194145666774781265195507333910989⟩ := by decide +kernel
theorem chunk034_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 34 24 12 = some ⟨-145787631425945082317158702792434113122,-58949515307835375298041068458844463936⟩ := by decide +kernel
theorem chunk034_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 34 36 12 = some ⟨-56839478104917167050359200577355500913,-30167504437503182136816877843334276852⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk034_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 34 24 12 12 chunk034_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 34 12 12 24 chunk034_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 34 0 12 36 chunk034_00 h01
  exact h00
theorem chunk035_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 35 0 12 = some ⟨-68694354426758288910442568884567049749,-3935706088793023906459009484938618305⟩ := by decide +kernel
theorem chunk035_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 35 12 12 = some ⟨-193292719054589387403630877210697860240,-42190113565844789954123626870746463315⟩ := by decide +kernel
theorem chunk035_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 35 24 12 = some ⟨-146240640859848442604373904991909828091,-57244715032741879000426849943072395915⟩ := by decide +kernel
theorem chunk035_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 35 36 12 = some ⟨-59120362510262161272660909217146987629,-31397101930151341037181316969044302792⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk035_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 35 24 12 12 chunk035_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 35 12 12 24 chunk035_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 35 0 12 36 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
