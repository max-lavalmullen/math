import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 20 0 12 = some ⟨3718831544917265202683116431171895685,8103819105298612557153766428839550606⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 20 12 12 = some ⟨17356797173460535044669607721388675818,32750630204025997541502767480681755810⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 20 24 12 = some ⟨20380288725744001165948426631613352107,39570841552892336767155305007319039894⟩ := by decide +kernel
theorem chunk020_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 20 36 12 = some ⟨13766517610542894216676247249669279096,27248644606415824656153719218770619859⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk020_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 20 24 12 12 chunk020_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 20 12 12 24 chunk020_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 20 0 12 36 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 21 0 12 = some ⟨3900902344906108099110382910974700367,8521989774215848666849236627239176072⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 21 12 12 = some ⟨17761022205764315477298935183090104873,33838054510725068037671992418157272766⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 21 24 12 = some ⟨20560120616273781129753391108750958117,40003370214041581328117494479549956489⟩ := by decide +kernel
theorem chunk021_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 21 36 12 = some ⟨13968934636722332506089546592941315005,27383922682634434579302186136851303984⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk021_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 21 24 12 12 chunk021_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 21 12 12 24 chunk021_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 21 0 12 36 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
