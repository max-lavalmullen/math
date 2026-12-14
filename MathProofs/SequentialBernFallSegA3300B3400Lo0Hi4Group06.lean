import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 0 12 = some ⟨4720802512832919880758829166596336925,12359792010286355624282664946464957996⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 12 12 = some ⟨16402481741987667290452147795839061747,39148289451783396345606557469167784602⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 24 12 = some ⟨12284535127418540309183432017693430664,31478728511540507835365732440275307573⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 36 12 = some ⟨4787013527424942150226717863087003826,12419189650039329976451979457399078664⟩ := by decide +kernel
theorem chunk012_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 48 12 = some ⟨1096969151059166797797010433455367142,2941017663105508004576037098236287593⟩ := by decide +kernel
theorem chunk012_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 60 12 = some ⟨148983197909127148630908507980526894,434578905294864874773262454579154814⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk012_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 48 12 12 chunk012_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 36 12 24 chunk012_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 24 12 36 chunk012_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 12 12 48 chunk012_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 12 0 12 60 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 0 12 = some ⟨5134389454045880244679691037519462760,13522928870445778592627933512276989760⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 12 12 = some ⟨17123963264802954227575097042956510124,41144606907464767319474374417423960157⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 24 12 = some ⟨12769550919567200110264986129376714188,32150126804267984814947587689832985349⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 36 12 = some ⟨5092599364594525255923917800253233797,12793392200651200116552172843546261968⟩ := by decide +kernel
theorem chunk013_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 48 12 = some ⟨1184781065965429803821738635903631369,3092210947162371012036307792554554865⟩ := by decide +kernel
theorem chunk013_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 60 12 = some ⟨160294763906136382124839712296024215,461094582198255037639023352221923140⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk013_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 48 12 12 chunk013_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 36 12 24 chunk013_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 24 12 36 chunk013_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 12 12 48 chunk013_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 13 0 12 60 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
