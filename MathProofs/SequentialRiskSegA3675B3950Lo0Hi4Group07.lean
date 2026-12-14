import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 0 12 = some ⟨9319737349362977750150629146034174072,27583204193782288530753213615058732779⟩ := by decide +kernel
theorem chunk014_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 12 12 = some ⟨42113035409023646725347932065247275374,78716943015339716117348121542736901975⟩ := by decide +kernel
theorem chunk014_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 24 12 = some ⟨35909155479004790009598413803005249955,62069457594622593092286106281931099675⟩ := by decide +kernel
theorem chunk014_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 36 12 = some ⟨13083454607750679389248906116375666066,24145433344810273128886244092784563848⟩ := by decide +kernel
theorem chunk014_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 48 12 = some ⟨2576347837411744021638741567967766540,5429412285200321376453861773812667412⟩ := by decide +kernel
theorem chunk014_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 60 12 = some ⟨298762079508030050374737524466082324,744014442661965271391849407966591177⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk014_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 48 12 12 chunk014_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 36 12 24 chunk014_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 24 12 36 chunk014_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 12 12 48 chunk014_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 14 0 12 60 chunk014_00 h01
  exact h00
theorem chunk015_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 0 12 = some ⟨10608192750184949268197501669744958689,31207409098861854334095992809562305191⟩ := by decide +kernel
theorem chunk015_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 12 12 = some ⟨47448083317095878484546391968534060609,86184348430309182845875337787362496828⟩ := by decide +kernel
theorem chunk015_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 24 12 = some ⟨39690255809990779594100043761090883328,66336365167438516577158910908597043095⟩ := by decide +kernel
theorem chunk015_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 36 12 = some ⟨14107188439484254037255218302395238167,25602331096295359995538812399098866276⟩ := by decide +kernel
theorem chunk015_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 48 12 = some ⟨2721412880014609132592098322176869035,5731430157720429662003846028174060238⟩ := by decide +kernel
theorem chunk015_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 60 12 = some ⟨309988293472164571491824520882811811,780549334554977970214186880951714618⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk015_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 48 12 12 chunk015_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 36 12 24 chunk015_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 24 12 36 chunk015_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 12 12 48 chunk015_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 15 0 12 60 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
