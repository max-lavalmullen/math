import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 0 12 = some ⟨-29968049145777844187839120279720643503,-6079572225743581859851412110088670154⟩ := by decide +kernel
theorem chunk052_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 12 12 = some ⟨-106365837675524281892210670201768405947,-39118557730976171588126381338653332088⟩ := by decide +kernel
theorem chunk052_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 24 12 = some ⟨-119361330779442010846039853751356854474,-54890835310660829068851095613192168233⟩ := by decide +kernel
theorem chunk052_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 36 12 = some ⟨-74020020549428966041706643580594907044,-35211726470806025299846715362595605378⟩ := by decide +kernel
theorem chunk052_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 48 12 = some ⟨-26338836410746276959120720580700839473,-10620153677904246196639234743865092022⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk052_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 36 12 12 chunk052_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 24 12 24 chunk052_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 12 12 36 chunk052_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 0 12 48 chunk052_00 h01
  exact h00
theorem chunk053_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 0 12 = some ⟨-30804339468489679714967574153199884607,-6535008894722594796109099849268804280⟩ := by decide +kernel
theorem chunk053_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 12 12 = some ⟨-109659075787097136580889178734738891627,-41055942892734011567286904378209400371⟩ := by decide +kernel
theorem chunk053_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 24 12 = some ⟨-124324250461974883833800335139918602942,-57685543212009451669514946772979967603⟩ := by decide +kernel
theorem chunk053_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 36 12 = some ⟨-78567661860052726603754034623491549593,-37665306135151957064056999645731017741⟩ := by decide +kernel
theorem chunk053_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 48 12 = some ⟨-28796268973553247966987052987190880694,-12021213550002277575796767488820035386⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk053_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 36 12 12 chunk053_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 24 12 24 chunk053_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 12 12 36 chunk053_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 0 12 48 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
