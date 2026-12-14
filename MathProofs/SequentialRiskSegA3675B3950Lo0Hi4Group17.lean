import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 0 12 = some ⟨13879201411947318676362635787238994567,40735934750824193009683131675984053201⟩ := by decide +kernel
theorem chunk034_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 12 12 = some ⟨50529681625372764984148793202056939123,96410007823854628488877972333193854813⟩ := by decide +kernel
theorem chunk034_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 24 12 = some ⟨41618541253248039810419780730489182643,69394904831678929091844952150431206781⟩ := by decide +kernel
theorem chunk034_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 36 12 = some ⟨14963294463853309774573771712599819815,23560868533242763468583873867992683365⟩ := by decide +kernel
theorem chunk034_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 48 12 = some ⟨2434498124135738821287168606211709179,4681045311093583140978005236583415879⟩ := by decide +kernel
theorem chunk034_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 60 12 = some ⟨218368680164194282481235979957631916,548111423038287119512288433922202579⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk034_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 48 12 12 chunk034_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 36 12 24 chunk034_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 24 12 36 chunk034_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 12 12 48 chunk034_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 34 0 12 60 chunk034_00 h01
  exact h00
theorem chunk035_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 0 12 = some ⟨12889679866390750714170765762651025511,38324380642808296960426828124027773064⟩ := by decide +kernel
theorem chunk035_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 12 12 = some ⟨47228829703248118038569531816364146916,91994704901817179609535451541792368518⟩ := by decide +kernel
theorem chunk035_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 24 12 = some ⟨39425607562975248605068873117009671970,67424439559083542142560825855498964582⟩ := by decide +kernel
theorem chunk035_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 36 12 = some ⟨14282106468729195298380647608436166584,22797353113655656093177259220356748221⟩ := by decide +kernel
theorem chunk035_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 48 12 = some ⟨2340317512145645849335905887983942884,4436191727605111995233273970936271096⟩ := by decide +kernel
theorem chunk035_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 60 12 = some ⟨207431223192487202069651521920489092,514766043097259257843212809112190421⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk035_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 48 12 12 chunk035_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 36 12 24 chunk035_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 24 12 36 chunk035_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 12 12 48 chunk035_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 35 0 12 60 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
