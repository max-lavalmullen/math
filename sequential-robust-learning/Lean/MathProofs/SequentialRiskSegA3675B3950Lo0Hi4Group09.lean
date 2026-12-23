import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 0 12 = some ⟨14558114098590955311056466642121406778,41005841306894453951157801890881462770⟩ := by decide +kernel
theorem chunk018_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 12 12 = some ⟨61806918947891543589882100440557840351,104657712683742772546998076893915525942⟩ := by decide +kernel
theorem chunk018_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 24 12 = some ⟨49442802388505492301380280972934157247,74977323970026265727502630322742270523⟩ := by decide +kernel
theorem chunk018_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 36 12 = some ⟨16593266192502612035174177115951930536,28613388627094299530636091286728508356⟩ := by decide +kernel
theorem chunk018_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 48 12 = some ⟨3051777420075406930889291582271667160,6323297158645770836079310112402686695⟩ := by decide +kernel
theorem chunk018_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 60 12 = some ⟨333511417386538303499908977900500097,844906523997375770190184651990616578⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk018_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 48 12 12 chunk018_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 36 12 24 chunk018_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 24 12 36 chunk018_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 12 12 48 chunk018_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 18 0 12 60 chunk018_00 h01
  exact h00
theorem chunk019_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 0 12 = some ⟨15780402998057747166251528283724443769,43685340436434884029371700625473667118⟩ := by decide +kernel
theorem chunk019_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 12 12 = some ⟨65393454914349578562846772049075211595,109294987857853063922089473476304444917⟩ := by decide +kernel
theorem chunk019_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 24 12 = some ⟨52028024986198076941272296482207086390,76450503822171139051224680620267128533⟩ := by decide +kernel
theorem chunk019_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 36 12 = some ⟨17191712472555601429025897437276916094,29126729758692815893245208627230940080⟩ := by decide +kernel
theorem chunk019_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 48 12 = some ⟨3130422101160938723401648688997783659,6413758605787942483666102856744431722⟩ := by decide +kernel
theorem chunk019_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 60 12 = some ⟨337266567857294659758946260915795472,850290398519630188897398085905413209⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk019_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 48 12 12 chunk019_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 36 12 24 chunk019_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 24 12 36 chunk019_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 12 12 48 chunk019_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 19 0 12 60 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
