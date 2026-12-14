import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 0 12 = some ⟨15737108070266630557464140481211113994,45217581317616220208672376385506033584⟩ := by decide +kernel
theorem chunk032_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 12 12 = some ⟨57033266297457791236409584316799799867,104721121017330152178613196334388636413⟩ := by decide +kernel
theorem chunk032_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 24 12 = some ⟨46128922963949108540156144726689620895,72842830450576071398207226505058444946⟩ := by decide +kernel
theorem chunk032_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 36 12 = some ⟨16280390593503275228175025042868375626,25052810867381207380892859051307652292⟩ := by decide +kernel
theorem chunk032_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 48 12 = some ⟨2639213575004630541069956782254908996,5150008129784108815535270692130151482⟩ := by decide +kernel
theorem chunk032_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 60 12 = some ⟨242546075775523942211319514147312881,612571920918142371860861904342976468⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk032_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 48 12 12 chunk032_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 36 12 24 chunk032_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 24 12 36 chunk032_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 12 12 48 chunk032_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 32 0 12 60 chunk032_00 h01
  exact h00
theorem chunk033_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 0 12 = some ⟨14817528187018520913388949391309881599,42974467841661341882952536573578719039⟩ := by decide +kernel
theorem chunk033_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 12 12 = some ⟨53809338828069326823626702550232648969,100659004714165728701972048020542058216⟩ := by decide +kernel
theorem chunk033_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 24 12 = some ⟨43932193212606503914029318207265726864,71190255692292603636706683107774797680⟩ := by decide +kernel
theorem chunk033_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 36 12 = some ⟨15673962741977019164671176040600603393,24229675405932577960603764056837959337⟩ := by decide +kernel
theorem chunk033_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 48 12 = some ⟨2541833691210560757240241824215010796,4906355569999732129215646640477149560⟩ := by decide +kernel
theorem chunk033_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 60 12 = some ⟨230623571242859652758580211642406147,579943064719841022737103100999239206⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk033_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 48 12 12 chunk033_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 36 12 24 chunk033_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 24 12 36 chunk033_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 12 12 48 chunk033_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 33 0 12 60 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
