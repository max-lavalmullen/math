import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 0 12 = some ⟨-22684761838574169804845202108744229,13192809619085859285903329635870261⟩ := by decide +kernel
theorem chunk000_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 12 12 = some ⟨-105111818210377946588813251105313754,61454302859256644494821486949228667⟩ := by decide +kernel
theorem chunk000_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 24 12 = some ⟨-152431819693713921584700909537220625,89043602222648105049792136905037534⟩ := by decide +kernel
theorem chunk000_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 36 12 = some ⟨-117835962537844543068394311212172699,68866596584240780490050280963615736⟩ := by decide +kernel
theorem chunk000_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 48 12 = some ⟨-56438917167597062417930261195054452,32938609239861595645480706126466544⟩ := by decide +kernel
theorem chunk000_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 60 12 = some ⟨-17839496309397468647772240662887265,10408777172877162829960579467666682⟩ := by decide +kernel
theorem chunk000_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 72 12 = some ⟨-3857871624620580610386980121204828,2241522815136017762415644770715128⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk000_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 60 12 12 chunk000_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 48 12 24 chunk000_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 36 12 36 chunk000_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 24 12 48 chunk000_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 12 12 60 chunk000_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 0 12 72 chunk000_00 h01
  exact h00
theorem chunk001_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 0 12 = some ⟨-133203228865323262588222982694167685,39566836725042151404273997306932420⟩ := by decide +kernel
theorem chunk001_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 12 12 = some ⟨-605831502965434496380413183212916815,137332065990904800121646510912007222⟩ := by decide +kernel
theorem chunk001_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 24 12 = some ⟨-872104691506299288050036801809764241,173992840768574885679132941111500926⟩ := by decide +kernel
theorem chunk001_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 36 12 = some ⟨-664758185797088952561937939638876040,128807455398406403363905093439526148⟩ := by decide +kernel
theorem chunk001_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 48 12 = some ⟨-316177000065142659593012373434907258,58186055048360884939321508546710370⟩ := by decide +kernel
theorem chunk001_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 60 12 = some ⟨-99165345596975874076864245496858477,17756660153093754957556853818059332⟩ := by decide +kernel
theorem chunk001_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 72 12 = some ⟨-21108172610639095395282191661069986,3731568876834625949184435402618769⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk001_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 60 12 12 chunk001_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 48 12 24 chunk001_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 36 12 36 chunk001_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 24 12 48 chunk001_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 12 12 60 chunk001_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 0 12 72 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
