import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 0 12 = some ⟨-43637586342853139690783445192883902376,6298517464349405243205467902916932054⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 12 12 = some ⟨-133686947566855294833213880965933684633,-3004974201260696295215744546468718459⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 24 12 = some ⟨-93799844181119054975660858623224809552,-7723489081474703343530521678038274225⟩ := by decide +kernel
theorem chunk016_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 36 12 = some ⟨-24830171375259443737406467858223107081,-537550591717900630434865535515743924⟩ := by decide +kernel
theorem chunk016_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 48 12 = some ⟨-1864747233147113665470293345835728404,2552585362663610881209758262487992218⟩ := by decide +kernel
theorem chunk016_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 60 12 = some ⟨88116246642993774218512032458077927,1032056057791095975566510942149824061⟩ := by decide +kernel
theorem chunk016_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 72 12 = some ⟨25792270122058746049468359064744647,180731056855181931094052303384107898⟩ := by decide +kernel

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
theorem chunk017_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 0 12 = some ⟨-56671731281670709149294440389366828707,3605942981398744007001526901563266368⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 12 12 = some ⟨-166641367253708649335286799181243160223,-12474659047094158731411187408768100060⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 24 12 = some ⟨-108422496612328077807616966142457345095,-14403255995363812501860752565503601381⟩ := by decide +kernel
theorem chunk017_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 36 12 = some ⟨-27421199464045881560735856067989838307,-1966246420838989601197653299446050599⟩ := by decide +kernel
theorem chunk017_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 48 12 = some ⟨-1955206856639989433384220665753212078,2394005858827101194234661257742211529⟩ := by decide +kernel
theorem chunk017_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 60 12 = some ⟨95652879245467913685744550612977923,1028669807131360733766693594287318835⟩ := by decide +kernel
theorem chunk017_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 72 12 = some ⟨25645239837042723460018328062709987,176687734589696779762574463838804879⟩ := by decide +kernel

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

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
