import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 6 0 12 = some ⟨460574588782626969634902276084165046,1744574172910015053051793725731090444⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 6 12 12 = some ⟨2467165268198754006566297578960062929,8050704681839397567337896629926526306⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 6 24 12 = some ⟨2939846655380516840073511968789498107,11386881604472414764979746717591240316⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 6 36 12 = some ⟨1751813827122908411225234369911044159,8599487437144041943191111387817373414⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk006_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 6 24 12 12 chunk006_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 6 12 12 24 chunk006_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 6 0 12 36 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 7 0 12 = some ⟨500228159692618272934473574348859654,2395577472218860403321453151578610314⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 7 12 12 = some ⟨2738587261199417732814953102397470874,10495839293095016397407228850201042762⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 7 24 12 = some ⟨2819225031913811458014043846155147897,13947742627950621156693314064711485601⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 7 36 12 = some ⟨1386050810203080420621347733934064867,9753608297742597705259414960383470224⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk007_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 7 24 12 12 chunk007_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 7 12 12 24 chunk007_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 7 0 12 36 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
