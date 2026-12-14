import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 0 12 = some ⟨3524778527158174721056474260044186763,9389404596552516522257599700632806505⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 12 12 = some ⟨13209685961462882969333953951973830826,32296107471840896762337237210355580596⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 24 12 = some ⟨10297095710925750644905903602797522242,27923662345041045057375971517277906169⟩ := by decide +kernel
theorem chunk010_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 36 12 = some ⟨3919047151838411416618526877848453132,11212471220028520277215670857227292677⟩ := by decide +kernel
theorem chunk010_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 48 12 = some ⟨880397680416537317986960181819118996,2598993769173623528940439170133459302⟩ := by decide +kernel
theorem chunk010_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 60 12 = some ⟨119776939687607142653504857116896002,375809831625662293220202813864959901⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk010_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 48 12 12 chunk010_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 36 12 24 chunk010_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 24 12 36 chunk010_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 12 12 48 chunk010_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 10 0 12 60 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 0 12 = some ⟨4169498276087616156062159159046384228,10947932956893511710898490606499458695⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 12 12 = some ⟨15037818141838995420515106078978716197,36164714377593717075012684871459607823⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 24 12 = some ⟨11433564861693291275863176797658682045,30091337586492467709784035427651339975⟩ := by decide +kernel
theorem chunk011_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 36 12 = some ⟨4374718748348751973135645577607895499,11928317437825432195966016331267440056⟩ := by decide +kernel
theorem chunk011_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 48 12 = some ⟨991362257940848099442133424745558250,2791191278986265804814516093701001585⟩ := by decide +kernel
theorem chunk011_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 60 12 = some ⟨134596831086512775490902465963485556,407789499214238075564904066607125829⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk011_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 48 12 12 chunk011_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 36 12 24 chunk011_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 24 12 36 chunk011_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 12 12 48 chunk011_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 11 0 12 60 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
