import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk046_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 0 12 = some ⟨3720112906578073654123700865726411592,13588057768227735916877401298599283677⟩ := by decide +kernel
theorem chunk046_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 12 12 = some ⟨16523278937700971595144806287987771775,43223188971523198035282400659176255120⟩ := by decide +kernel
theorem chunk046_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 24 12 = some ⟨17182303914892726928536332311093375129,41441977614816439692202285491845570482⟩ := by decide +kernel
theorem chunk046_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 36 12 = some ⟨6516404265612809303803327426916350748,14627001640651713154183474379141196218⟩ := by decide +kernel
theorem chunk046_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 48 12 = some ⟨1137984429939255988275554482733613338,2283599757687068801603749352519502505⟩ := by decide +kernel
theorem chunk046_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 60 12 = some ⟨98788857910533154535117757487468357,219096262583091465281346987588727777⟩ := by decide +kernel

theorem row046 : row 46 = some (R 46) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk046_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 48 12 12 chunk046_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 36 12 24 chunk046_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 24 12 36 chunk046_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 12 12 48 chunk046_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 46 0 12 60 chunk046_00 h01
  exact h00
theorem chunk047_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 0 12 = some ⟨3195731128645389495466386572454598612,11978683879159103125291512579186191931⟩ := by decide +kernel
theorem chunk047_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 12 12 = some ⟨14588963518585487806563157101292679957,39464018948711216860928447606718665466⟩ := by decide +kernel
theorem chunk047_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 24 12 = some ⟨15574566471283406981898599976910830051,39054622951796635286189235926146077949⟩ := by decide +kernel
theorem chunk047_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 36 12 = some ⟨5937181247604946305407722984975799653,13859101800604018629876021678544865084⟩ := by decide +kernel
theorem chunk047_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 48 12 = some ⟨1029801811627741897261790223066132863,2145600696992816019679164285542088453⟩ := by decide +kernel
theorem chunk047_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 60 12 = some ⟨91081939607754169642980191965136166,199418942239040643088968161679945692⟩ := by decide +kernel

theorem row047 : row 47 = some (R 47) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk047_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 48 12 12 chunk047_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 36 12 24 chunk047_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 24 12 36 chunk047_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 12 12 48 chunk047_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 47 0 12 60 chunk047_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
