import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 0 12 = some ⟨-50261527211003820292802580081027220035,-12987724198919806758051125566729995927⟩ := by decide +kernel
theorem chunk032_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 12 12 = some ⟨-97655225483641874868476039295936009542,-42909113462277707948201324355871418144⟩ := by decide +kernel
theorem chunk032_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 24 12 = some ⟨-37835505107849131184044159089234405425,-16180180061784807704569570949163310209⟩ := by decide +kernel
theorem chunk032_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 36 12 = some ⟨-1993287910832588370481093896461527307,1461364816353715313841833462618276864⟩ := by decide +kernel
theorem chunk032_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 48 12 = some ⟨600073183369459352095083594459170069,1733602796901722404192967373172618333⟩ := by decide +kernel
theorem chunk032_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 60 12 = some ⟨98561919140911266102221407353252701,296780314200072806685609372261941780⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk032_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 48 12 12 chunk032_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 36 12 24 chunk032_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 24 12 36 chunk032_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 12 12 48 chunk032_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 32 0 12 60 chunk032_00 h01
  exact h00
theorem chunk033_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 0 12 = some ⟨-51991368035197893692648764105741707314,-14179659915097660939030848890881550334⟩ := by decide +kernel
theorem chunk033_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 12 12 = some ⟨-102922166750189532363569402733433538826,-46087093392867545575071739887958252184⟩ := by decide +kernel
theorem chunk033_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 24 12 = some ⟨-42026981101576329462930575945625242629,-18350058196542248171725964450019618952⟩ := by decide +kernel
theorem chunk033_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 36 12 = some ⟨-3004286555749640832870891329725225812,593872878200362854779135042317222492⟩ := by decide +kernel
theorem chunk033_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 48 12 = some ⟨505742365248975890087754577750653387,1536732154828773217024016157597503929⟩ := by decide +kernel
theorem chunk033_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 60 12 = some ⟨89025700937900149916188435312447673,270912179266580415849738162990149937⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk033_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 48 12 12 chunk033_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 36 12 24 chunk033_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 24 12 36 chunk033_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 12 12 48 chunk033_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 33 0 12 60 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
