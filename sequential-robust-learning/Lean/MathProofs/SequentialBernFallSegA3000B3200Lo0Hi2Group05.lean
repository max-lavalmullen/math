import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 0 12 = some ⟨512354229633493492115686559597009387,1398115631921556083000876052517833767⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 12 12 = some ⟨3317770101570784910141660321303056195,7299894731190638698946952121311230485⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 24 12 = some ⟨6048245889362714205864463363499377056,13549548541167608646762519900868922365⟩ := by decide +kernel
theorem chunk010_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 36 12 = some ⟨6377802870982161240259301310290250547,15216720271088136401882616806639183126⟩ := by decide +kernel
theorem chunk010_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 48 12 = some ⟨4738271052118031118776569075319605657,12123152019019165795099196053119129854⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk010_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 36 12 12 chunk010_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 24 12 24 chunk010_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 12 12 36 chunk010_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 0 12 48 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 0 12 = some ⟨669667027975997818053943929318982831,1742969789367793269377337188085627448⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 12 12 = some ⟨4258609199541156277934576328989515044,9049470525382301415011511482963601434⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 24 12 = some ⟨7620483155334945558116752297628283962,16564202478857111014470019697193204337⟩ := by decide +kernel
theorem chunk011_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 36 12 = some ⟨7883045165982368109872897680209352676,18346220274097872178265991459816592087⟩ := by decide +kernel
theorem chunk011_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 48 12 = some ⟨5737159335207577505851367693723015203,14332384446961559522275637369008823474⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk011_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 36 12 12 chunk011_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 24 12 24 chunk011_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 12 12 36 chunk011_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 0 12 48 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
