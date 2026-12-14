import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 0 12 = some ⟨-97601854173300999383883290125030049,27898662109377409204483426853478503⟩ := by decide +kernel
theorem chunk002_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 12 12 = some ⟨-502291544479365249531530877038804036,101423953541905784879068435045552135⟩ := by decide +kernel
theorem chunk002_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 24 12 = some ⟨-953457686927781697834394202955979518,156251200699182573272411196096483902⟩ := by decide +kernel
theorem chunk002_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 36 12 = some ⟨-1162596607915085154109960508831237649,178026895538942824164794954169831308⟩ := by decide +kernel
theorem chunk002_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 48 12 = some ⟨-1022796852876260934513138256437685411,144290112674370223393836879558191110⟩ := by decide +kernel
theorem chunk002_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 60 12 = some ⟨-697750499183665511240390486273146115,96182554106007465054953520586790860⟩ := by decide +kernel
theorem chunk002_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 72 12 = some ⟨-382405551014988521643878147094561559,51837790915795353907893949939136694⟩ := by decide +kernel
theorem chunk002_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 84 12 = some ⟨-169766130636170865274958263375396561,22328028023672541511838532799617583⟩ := by decide +kernel
theorem chunk002_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 96 12 = some ⟨-62047904653635697616380659249012495,8107650186872658763623469115123877⟩ := by decide +kernel
theorem chunk002_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 108 12 = some ⟨-18864069644138560244351851860983231,2455532625925754391789942321178814⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk002_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 96 12 12 chunk002_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 84 12 24 chunk002_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 72 12 36 chunk002_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 60 12 48 chunk002_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 48 12 60 chunk002_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 36 12 72 chunk002_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 24 12 84 chunk002_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 12 12 96 chunk002_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 2 0 12 108 chunk002_00 h01
  exact h00
theorem chunk003_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 0 12 = some ⟨-210894060318806338380184580158127227,35763913431440742586535600036725867⟩ := by decide +kernel
theorem chunk003_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 12 12 = some ⟨-1077550297835531449523592680466935493,93610235294205530286916680881546324⟩ := by decide +kernel
theorem chunk003_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 24 12 = some ⟨-2060880510844740873954138916242401156,100365838123094946176857921189805460⟩ := by decide +kernel
theorem chunk003_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 36 12 = some ⟨-2483464694062284062486413409970594242,78234264043555991369321116479749661⟩ := by decide +kernel
theorem chunk003_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 48 12 = some ⟨-2176563149003609531694754973070041053,50576540910714554714886042425292540⟩ := by decide +kernel
theorem chunk003_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 60 12 = some ⟨-1471862541699405453786038621104369807,23108314799482513552150908725825961⟩ := by decide +kernel
theorem chunk003_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 72 12 = some ⟨-794942866375490345229436431988136382,8764950157349957733357128550968989⟩ := by decide +kernel
theorem chunk003_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 84 12 = some ⟨-348798868833755339511451499427335288,2915996321612400417902727181307089⟩ := by decide +kernel
theorem chunk003_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 96 12 = some ⟨-125285678918096919936407040959154433,609943966212496311874308301166301⟩ := by decide +kernel
theorem chunk003_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 108 12 = some ⟨-37327785854525497088787181603582157,138472449004597713857383203691095⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk003_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 96 12 12 chunk003_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 84 12 24 chunk003_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 72 12 36 chunk003_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 60 12 48 chunk003_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 48 12 60 chunk003_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 36 12 72 chunk003_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 24 12 84 chunk003_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 12 12 96 chunk003_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 3 0 12 108 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
