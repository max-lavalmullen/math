import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 0 12 = some ⟨-165146533981706614761589412014558519197,95251481864794512488689364759592860742⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 12 12 = some ⟨-380156263640965544396958850064031833758,82134310315718802016643745216093470179⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 24 12 = some ⟨-248949444647299362083308516466213159777,-52471527959880005855860748601829094660⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 36 12 = some ⟨-67763167911272444501302328244069685090,-26116277540422397656206861420832399728⟩ := by decide +kernel
theorem chunk030_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 48 12 = some ⟨-7806648694939830982899017407671986180,-1861648034076308890394753998426522149⟩ := by decide +kernel
theorem chunk030_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 60 12 = some ⟨-187698222595614644502872410898580102,255926497377135826950621931412014850⟩ := by decide +kernel
theorem chunk030_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 72 12 = some ⟨6972290853272940109051684665646670,68044028094602013416688635119929906⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk030_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 60 12 12 chunk030_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 48 12 24 chunk030_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 36 12 36 chunk030_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 24 12 48 chunk030_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 12 12 60 chunk030_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 0 12 72 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 0 12 = some ⟨-152092396793312692533929083568538403782,128612167142663810344310323979494300832⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 12 12 = some ⟨-343353455479135047302911277808981546739,148311107180159432372510957781455003330⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 24 12 = some ⟨-249423792248350452036922988732595198523,-43025048433461351899009341344508660952⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 36 12 = some ⟨-73862459739372809941556885429581234956,-27872693111851754928327878623446459192⟩ := by decide +kernel
theorem chunk031_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 48 12 = some ⟨-8698967790827433855858264965624989229,-2261893440892062621329760762711390764⟩ := by decide +kernel
theorem chunk031_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 60 12 = some ⟨-261575042209994355032914919779655456,176343223280447778174783661547573041⟩ := by decide +kernel
theorem chunk031_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 72 12 = some ⟨5701236996677738466052194035262937,61120266731929141388571726490617777⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk031_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 60 12 12 chunk031_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 48 12 24 chunk031_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 36 12 36 chunk031_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 24 12 48 chunk031_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 12 12 60 chunk031_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 0 12 72 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
