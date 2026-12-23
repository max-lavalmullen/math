import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 0 12 = some ⟨65682774117839728346448779970101601,406296202059146766174202976654425354⟩ := by decide +kernel
theorem chunk002_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 12 12 = some ⟨316951601911039999443845040681072983,1830713241332179232322367098982478843⟩ := by decide +kernel
theorem chunk002_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 24 12 = some ⟨324132328605117823718638258418419782,2282078742417757356975177416771075509⟩ := by decide +kernel
theorem chunk002_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 36 12 = some ⟨127537897177313873315435458043682771,1354290586710537574816465861470191829⟩ := by decide +kernel
theorem chunk002_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 48 12 = some ⟨24314213815695174071590204290112506,440986155591469204000379116767525717⟩ := by decide +kernel
theorem chunk002_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 60 12 = some ⟨2227771766738985906258751011515978,83669008051664616638054420245586221⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk002_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 48 12 12 chunk002_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 36 12 24 chunk002_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 24 12 36 chunk002_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 12 12 48 chunk002_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 2 0 12 60 chunk002_00 h01
  exact h00
theorem chunk003_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 0 12 = some ⟨202890590184375695138781591167919178,942136129690585027012285505471555982⟩ := by decide +kernel
theorem chunk003_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 12 12 = some ⟨962380732065467045836058207605928857,4185152613179096988753536120598473805⟩ := by decide +kernel
theorem chunk003_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 24 12 = some ⟨882598851354380269951952099160472349,5167374909331531265157083840412877249⟩ := by decide +kernel
theorem chunk003_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 36 12 = some ⟨287425392581489331502154088885821242,2978705839135439051443680825785427763⟩ := by decide +kernel
theorem chunk003_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 48 12 = some ⟨39831499631150991470979323848552475,924753186541652264314887773266477521⟩ := by decide +kernel
theorem chunk003_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 60 12 = some ⟨-3244547671914229187991507830447999,164011821491570016768657981852121138⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk003_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 48 12 12 chunk003_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 36 12 24 chunk003_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 24 12 36 chunk003_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 12 12 48 chunk003_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 3 0 12 60 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
