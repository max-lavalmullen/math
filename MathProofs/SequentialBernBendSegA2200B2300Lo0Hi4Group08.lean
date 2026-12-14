import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 0 12 = some ⟨-43032621317326120496224955148830414847,272233383764680979563478015578207695⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 12 12 = some ⟨-127461307057705685040399789115548107327,-19831917586463453171653424214053122920⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 24 12 = some ⟨-83369503509997384929041777951224403852,-19148113323269376110276940634906038865⟩ := by decide +kernel
theorem chunk016_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 36 12 = some ⟨-20723581068375229932194891162318675351,-3438405393415584022376724927730866260⟩ := by decide +kernel
theorem chunk016_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 48 12 = some ⟨-1117731721205036352249901917590501424,1838120631767412024188506892435034105⟩ := by decide +kernel
theorem chunk016_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 60 12 = some ⟨161651066553769824562595942707586609,989416868946934967373710280321812874⟩ := by decide +kernel
theorem chunk016_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 72 12 = some ⟨36759820281588305059321985823562424,187536020453582916160432866660107871⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk016_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 60 12 12 chunk016_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 48 12 24 chunk016_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 36 12 36 chunk016_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 24 12 48 chunk016_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 12 12 60 chunk016_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 0 12 72 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 0 12 = some ⟨-54155393776440152986696378909405364540,-2246157981875496311351664360575866922⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 12 12 = some ⟨-154630025352052114466063989161050612219,-29584800030904993697684604313610811277⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 24 12 = some ⟨-94809662350672772834910558598848804745,-25778603703256822844485308048822874179⟩ := by decide +kernel
theorem chunk017_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 36 12 = some ⟨-22877388257414741109686331536744180289,-4719578944535656091739270742788904650⟩ := by decide +kernel
theorem chunk017_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 48 12 = some ⟨-1229237676284544050510061066820426469,1647334640638448088290761706239991196⟩ := by decide +kernel
theorem chunk017_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 60 12 = some ⟨163618763044956217147451489788564341,977654075858828670202077144842397095⟩ := by decide +kernel
theorem chunk017_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 72 12 = some ⟨35828874420234040215028988948974815,182649242590234458496042398988185620⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk017_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 60 12 12 chunk017_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 48 12 24 chunk017_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 36 12 36 chunk017_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 24 12 48 chunk017_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 12 12 60 chunk017_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 0 12 72 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
