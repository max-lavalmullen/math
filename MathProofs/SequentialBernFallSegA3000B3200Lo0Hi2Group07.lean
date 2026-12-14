import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 0 12 = some ⟨1207625393834181830300983689974623380,2989893917478030306921411512681995317⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 12 12 = some ⟨7586677475775063937908155154081726615,15066576092828919020293684290482068028⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 24 12 = some ⟨12893404545679545854096400479490034221,26410932934005978532519675026941027770⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 36 12 = some ⟨12548764208584946898533344897124271992,27725638383227911446692517071818022709⟩ := by decide +kernel
theorem chunk014_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 48 12 = some ⟨8686120199893607058362924989706739977,20592682673455985066507220650617176613⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk014_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 36 12 12 chunk014_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 24 12 24 chunk014_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 12 12 36 chunk014_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 0 12 48 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 0 12 = some ⟨1433896751105609264927366801436769176,3445348514114329388017441431584748539⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 12 12 = some ⟨8779254571493626168427008734521041050,17244163704863919869314246282524802797⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 24 12 = some ⟨14615454254305459159170695170867740788,29740639013347969547560216203920819272⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 36 12 = some ⟨13994030273125301926998107870737882564,30644483163855529921381995001794651489⟩ := by decide +kernel
theorem chunk015_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 48 12 = some ⟨9597029025153770455612157238731260644,22326482127865790003116431660666409471⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk015_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 36 12 12 chunk015_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 24 12 24 chunk015_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 12 12 36 chunk015_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 0 12 48 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
