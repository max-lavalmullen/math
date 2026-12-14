import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 0 12 = some ⟨2939018404048706386723583305157113,13712276249298483794117272142032711⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 12 12 = some ⟨18563570359693885808617006136492735,77360999363944256517862754854715507⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 24 12 = some ⟨36482374444236060531520268032220650,152409574229623043073620469979708751⟩ := by decide +kernel
theorem chunk002_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 36 12 = some ⟨43147700829791494269167252469353615,185941022618189949513271002890312778⟩ := by decide +kernel
theorem chunk002_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 48 12 = some ⟨36531766993579593154087899504486521,164365592003000318645857203372647503⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk002_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 36 12 12 chunk002_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 24 12 24 chunk002_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 12 12 36 chunk002_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 2 0 12 48 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 0 12 = some ⟨9672550066881006936367221240438966,32230643495061147622388421318552919⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 12 12 = some ⟨61040143903663719398610135206303091,181179651711367698438537610158139764⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 24 12 = some ⟨119011516212898132200541474317233591,355047348043915863644774513890923514⟩ := by decide +kernel
theorem chunk003_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 36 12 = some ⟨139081789970659129865492812611456166,430545432079424959950578581825756588⟩ := by decide +kernel
theorem chunk003_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 48 12 = some ⟨116143879270605134338066387571589252,376507595954026497220866833753685669⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk003_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 36 12 12 chunk003_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 24 12 24 chunk003_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 12 12 36 chunk003_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 3 0 12 48 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
