import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 0 12 = some ⟨18970991509995164242773603807521520978,52133372415370220238866033366290159856⟩ := by decide +kernel
theorem chunk024_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 12 12 = some ⟨72612348122816449354589268821326372046,121182557959342168904965523276746390430⟩ := by decide +kernel
theorem chunk024_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 24 12 = some ⟨57108943351709504732245480224179804199,79537321704912821247502216917674388579⟩ := by decide +kernel
theorem chunk024_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 36 12 = some ⟨18408613300976074715980962174235571479,29770724490582811780985064052913440426⟩ := by decide +kernel
theorem chunk024_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 48 12 = some ⟨3161550293038390405133007310255255613,6453127912908283524928042470979119639⟩ := by decide +kernel
theorem chunk024_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 60 12 = some ⟨320529787124288217938630808928551249,821756900131648440837236267150015089⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk024_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 48 12 12 chunk024_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 36 12 24 chunk024_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 24 12 36 chunk024_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 12 12 48 chunk024_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 24 0 12 60 chunk024_00 h01
  exact h00
theorem chunk025_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 0 12 = some ⟨19075160498881628646275505011255978458,52523707279569349439829826777702862513⟩ := by decide +kernel
theorem chunk025_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 12 12 = some ⟨72140208996839275884132549717864535134,121539881583972588169614494028504815603⟩ := by decide +kernel
theorem chunk025_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 24 12 = some ⟨56851923301545912394897298679048073528,79561205085912640103130894686922160034⟩ := by decide +kernel
theorem chunk025_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 36 12 = some ⟨18376938915087604135594561123140846761,29601741282624191330459625634905666577⟩ := by decide +kernel
theorem chunk025_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 48 12 = some ⟨3136334976016438672716440481159055122,6395096542257232841302900464726364117⟩ := by decide +kernel
theorem chunk025_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 60 12 = some ⟨313486708781526680639817831065619688,808187819603584883691840329535540273⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk025_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 48 12 12 chunk025_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 36 12 24 chunk025_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 24 12 36 chunk025_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 12 12 48 chunk025_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 25 0 12 60 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
