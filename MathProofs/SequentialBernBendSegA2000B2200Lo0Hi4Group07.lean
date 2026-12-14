import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 0 12 = some ⟨-23152730368942393451312866913556137225,9806844532831252249118579347017587248⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 12 12 = some ⟨-77457448305532151384070107867084464101,15270798175716168859379478113890210249⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 24 12 = some ⟨-64482323256723491097392823636404355004,5401946737368337348552706811309993205⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 36 12 = some ⟨-19272498793582028254144594227828658971,2979498487699673265062835286768633208⟩ := by decide +kernel
theorem chunk014_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 48 12 = some ⟨-1696327393243944801710938613137987240,2861691734250573525643122242527018416⟩ := by decide +kernel
theorem chunk014_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 60 12 = some ⟨63412985153684554015906783291148479,1018298435951225751341753174655679764⟩ := by decide +kernel
theorem chunk014_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 72 12 = some ⟨24212991224647538618720583934517272,184965332740142436459186137131938978⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk014_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 60 12 12 chunk014_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 48 12 24 chunk014_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 36 12 36 chunk014_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 24 12 48 chunk014_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 12 12 60 chunk014_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 0 12 72 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 0 12 = some ⟨-32560674706552785977099726958879433976,8444344761702007897576460913720745610⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 12 12 = some ⟨-103982901930136897120267043453979205032,6572205790345518520214730133756227199⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 24 12 = some ⟨-79112356552131348648403950651073035718,-1587507828922480772055524239861705240⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 36 12 = some ⟨-22147997316627139007086363331632189982,1003579829374448023066966790287843326⟩ := by decide +kernel
theorem chunk015_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 48 12 = some ⟨-1790120036668401727853129607603724483,2710131221873779209689635904645229554⟩ := by decide +kernel
theorem chunk015_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 60 12 = some ⟨77344841356072994399683639161543627,1029546531059677513199714279554094917⟩ := by decide +kernel
theorem chunk015_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 72 12 = some ⟨25355187624905138673136911514535058,184089835959355187225098414533937589⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk015_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 60 12 12 chunk015_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 48 12 24 chunk015_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 36 12 36 chunk015_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 24 12 48 chunk015_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 12 12 60 chunk015_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 0 12 72 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
