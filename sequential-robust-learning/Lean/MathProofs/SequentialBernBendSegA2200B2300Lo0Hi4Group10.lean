import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 0 12 = some ⟨-89233207547219077459341952275172318663,-10301238121249900743962538434621894830⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 12 12 = some ⟨-231871046921766751790402731635098671381,-56716149019492022830315910878181018277⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 24 12 = some ⟨-125378742588756377524407247732956552243,-44494868489490613021290328650486114348⟩ := by decide +kernel
theorem chunk020_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 36 12 = some ⟨-29163348411324031325155856226600242816,-8798427837710901676995426440744476114⟩ := by decide +kernel
theorem chunk020_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 48 12 = some ⟨-1863899034946367020743337982459554936,783560340206037222782058033531195805⟩ := by decide +kernel
theorem chunk020_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 60 12 = some ⟨141129210745346473234428694591587283,849383355382361991332794369906381560⟩ := by decide +kernel
theorem chunk020_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 72 12 = some ⟨30258945035510322045287289021581813,155325721508556861637026795432631839⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk020_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 60 12 12 chunk020_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 48 12 24 chunk020_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 36 12 36 chunk020_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 24 12 48 chunk020_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 12 12 60 chunk020_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 0 12 72 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 0 12 = some ⟨-99913159874927423871683637307376221216,-12189994922177583472438578494755027984⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 12 12 = some ⟨-252780154979813659375973539944855148780,-62807986858100458083100390926677744562⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 24 12 = some ⟨-134888477070780445527326635930978433633,-49587685938634207710868689210238933729⟩ := by decide +kernel
theorem chunk021_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 36 12 = some ⟨-31525494026821408233757437014120855906,-10319216780031076207220075644792799890⟩ := by decide +kernel
theorem chunk021_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 48 12 = some ⟨-2219776397425397638608819492708604705,455439965601032016802067685678090909⟩ := by decide +kernel
theorem chunk021_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 60 12 = some ⟨125564437387584355900153186291059595,789564525678808517250554319490702133⟩ := by decide +kernel
theorem chunk021_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 72 12 = some ⟨27872213010924397865635831299668966,145582884986367054607562188911949224⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk021_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 60 12 12 chunk021_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 48 12 24 chunk021_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 36 12 36 chunk021_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 24 12 48 chunk021_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 12 12 60 chunk021_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 0 12 72 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
