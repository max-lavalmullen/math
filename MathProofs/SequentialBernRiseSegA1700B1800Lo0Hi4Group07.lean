import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 0 12 = some ⟨-26040950019471916239311314823848009296,-8400828431846602889249828639321754850⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 12 12 = some ⟨-91759706713200500901080016889486521006,-35521678422257132053109488292389516580⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 24 12 = some ⟨-85612208122085058729492846722150457139,-29154235556825966347501010023275152654⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 36 12 = some ⟨-37021867336295448013678140516750262590,-10942971334691895237970592682289152071⟩ := by decide +kernel
theorem chunk014_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 48 12 = some ⟨-9154504587205082640182693880843787860,-2372247630297402278892428863437505691⟩ := by decide +kernel
theorem chunk014_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 60 12 = some ⟨-1427157419629136882834050852778286337,-327098242274321185077943670262359627⟩ := by decide +kernel
theorem chunk014_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 72 12 = some ⟨-147471420814387360638170437207892564,-29909463284581358089368546346292960⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk014_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 60 12 12 chunk014_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 48 12 24 chunk014_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 36 12 36 chunk014_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 24 12 48 chunk014_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 12 12 60 chunk014_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 0 12 72 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 0 12 = some ⟨-29453272100387378554617628273136174090,-9988477148958403290494556484103480648⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 12 12 = some ⟨-101811648389019647238662501983921269918,-40303880535914279613799439750705100059⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 24 12 = some ⟨-91199645595635708991705080006254242622,-31774738990668158789534851006623232711⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 36 12 = some ⟨-37883928378640120632672848557041130664,-11501671835858636986933730709191510567⟩ := by decide +kernel
theorem chunk015_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 48 12 = some ⟨-9005470730052810484408641374528517669,-2400281299180803923560613351667516876⟩ := by decide +kernel
theorem chunk015_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 60 12 = some ⟨-1345238892769434379124025226401592433,-317490367122526237311609979900806926⟩ := by decide +kernel
theorem chunk015_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 72 12 = some ⟨-133116009629834272968546840281758418,-27787310006142940677495190327997338⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk015_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 60 12 12 chunk015_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 48 12 24 chunk015_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 36 12 36 chunk015_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 24 12 48 chunk015_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 12 12 60 chunk015_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 0 12 72 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
