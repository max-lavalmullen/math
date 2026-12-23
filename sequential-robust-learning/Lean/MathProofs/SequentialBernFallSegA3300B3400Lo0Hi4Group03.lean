import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 0 12 = some ⟨1032522116083726716306394590212831751,3394778321389823255674940709427751646⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 12 12 = some ⟨4479323396533075315770474471952288701,13443927967579908587121297097662370375⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 24 12 = some ⟨4090238318375443742136904495451043273,13781905414108904838685404223106482346⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 36 12 = some ⟨1663367836194820377293941398358388772,6372453774059399103757224960343921113⟩ := by decide +kernel
theorem chunk006_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 48 12 = some ⟨375898152793720366058126470409362953,1589481410310004177172123363590769180⟩ := by decide +kernel
theorem chunk006_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 60 12 = some ⟨51209499053430992667505413025471664,234073751639450088882948500302722632⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk006_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 48 12 12 chunk006_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 36 12 24 chunk006_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 24 12 36 chunk006_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 12 12 48 chunk006_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 6 0 12 60 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 0 12 = some ⟨1567946950789870150986082381514967887,4702133011497892277251547868788958695⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 12 12 = some ⟨6510641237975221001582887758712700604,18120309603402549899268024243707371449⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 24 12 = some ⟨5698128059253126811265647044668032175,17780495845472994606764368712014730402⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 36 12 = some ⟨2246520210690116342495672973696664712,7858575855742054283665535498277098765⟩ := by decide +kernel
theorem chunk007_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 48 12 = some ⟨501673955358711499047864108556873612,1895911894688269393356620945350386771⟩ := by decide +kernel
theorem chunk007_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 60 12 = some ⟨68382305167945708282707277061847266,273154025595850577026210460697551797⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk007_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 48 12 12 chunk007_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 36 12 24 chunk007_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 24 12 36 chunk007_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 12 12 48 chunk007_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 7 0 12 60 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
