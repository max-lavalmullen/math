import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 0 12 = some ⟨-295316200618329695632053154215511085156,83925205060617796122500922515088753745⟩ := by decide +kernel
theorem chunk030_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 12 12 = some ⟨-467416898571714704162909917970198840842,-59953160737592216809780781220151014821⟩ := by decide +kernel
theorem chunk030_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 24 12 = some ⟨-185712194568472038655462803548720739019,-70681193247003258943765749132040038658⟩ := by decide +kernel
theorem chunk030_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 36 12 = some ⟨-22192482764148506334893204619069183068,-6625460599071494638675822198652624326⟩ := by decide +kernel
theorem chunk030_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 48 12 = some ⟨-410501280600833464968916415415811450,312341059908544263679673773339334711⟩ := by decide +kernel
theorem chunk030_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 60 12 = some ⟨10389968481715034170722094788337516,79200631778676980824695836421260972⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk030_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 48 12 12 chunk030_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 36 12 24 chunk030_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 24 12 36 chunk030_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 12 12 48 chunk030_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 0 12 60 chunk030_00 h01
  exact h00
theorem chunk031_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 0 12 = some ⟨-293886897556085966283551381348266762431,112863097499460416725790743754902711462⟩ := by decide +kernel
theorem chunk031_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 12 12 = some ⟨-454485600679412739986425459904258856237,-30046627046688126778590722323800587393⟩ := by decide +kernel
theorem chunk031_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 24 12 = some ⟨-196886570614676646538505649921422368298,-73643150661208375767048532697296324779⟩ := by decide +kernel
theorem chunk031_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 36 12 = some ⟨-24514564425274590266152801206233244819,-7942518906624603609437696402410584321⟩ := by decide +kernel
theorem chunk031_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 48 12 = some ⟨-531534140300989718970991867915034888,200440105392064756762262760442627763⟩ := by decide +kernel
theorem chunk031_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 60 12 = some ⟨9186278647562363000123386439288208,72230528600915924058756193887132095⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk031_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 48 12 12 chunk031_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 36 12 24 chunk031_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 24 12 36 chunk031_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 12 12 48 chunk031_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 0 12 60 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
