import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 8 0 12 = some ⟨395956675895789324729358065129427574,3093898322151938410796140286243496681⟩ := by decide +kernel
theorem chunk008_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 8 12 12 = some ⟨2314247336578454219614826794475385798,12700485127956766362722929565403972934⟩ := by decide +kernel
theorem chunk008_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 8 24 12 = some ⟨1632348434574406521701025926389062163,15677788648248668162178965424421756946⟩ := by decide +kernel
theorem chunk008_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 8 36 12 = some ⟨384217073251352060572899521759652648,10125904233021987255202459501705021163⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk008_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 8 24 12 12 chunk008_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 8 12 12 24 chunk008_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 8 0 12 36 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 9 0 12 = some ⟨45464305457496630017315832205898485,3770606125928381263843873466734643777⟩ := by decide +kernel
theorem chunk009_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 9 12 12 = some ⟨847767792151922698394515436290116891,14343319358917217688088342646339168740⟩ := by decide +kernel
theorem chunk009_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 9 24 12 = some ⟨-1358881983105448843457451997667164146,16221781327989288607467407030798053320⟩ := by decide +kernel
theorem chunk009_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 9 36 12 = some ⟨-2100413064217539759119321198598960875,9649891563945187964492106864318613672⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk009_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 9 24 12 12 chunk009_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 9 12 12 24 chunk009_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 9 0 12 36 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
