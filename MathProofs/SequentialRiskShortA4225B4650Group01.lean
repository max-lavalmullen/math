import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 0 12 = some ⟨192302015616716358551066199046498899,4248327878287291185935068452112998888⟩ := by decide +kernel
theorem chunk002_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 12 12 = some ⟨535390695001306329540986030815504146,8137882180977882138965772134255431028⟩ := by decide +kernel
theorem chunk002_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 24 12 = some ⟨152012580577931277868959289394642338,2257752948843955978770391655643021737⟩ := by decide +kernel
theorem chunk002_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 36 12 = some ⟨9934884240051634711636698541033498,139971141718470844292067391563188349⟩ := by decide +kernel
theorem chunk002_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 48 12 = some ⟨160061847092820360007719705323314,2369183254382965494464530817473583⟩ := by decide +kernel
theorem chunk002_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 60 12 = some ⟨698678595975971795511737343557,11575630270489535471953682816338⟩ := by decide +kernel
theorem chunk002_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 72 12 = some ⟨857872745328345644749631903,16810630291635725996097410100⟩ := by decide +kernel
theorem chunk002_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 84 12 = some ⟨302512518260754552759448,7240153512989118644017329⟩ := by decide +kernel
theorem chunk002_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 96 12 = some ⟨29628227129243280967,946818972101130471471⟩ := by decide +kernel
theorem chunk002_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 108 12 = some ⟨855827118176845,36803636794053052⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk002_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 96 12 12 chunk002_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 84 12 24 chunk002_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 72 12 36 chunk002_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 60 12 48 chunk002_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 48 12 60 chunk002_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 36 12 72 chunk002_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 24 12 84 chunk002_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 12 12 96 chunk002_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 2 0 12 108 chunk002_00 h01
  exact h00
theorem chunk003_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 0 12 = some ⟨799835775303078021900973332330093512,8784965256329583187821177307485933693⟩ := by decide +kernel
theorem chunk003_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 12 12 = some ⟨2068686513854331660804596084868959192,16062479394891276620845060496372800840⟩ := by decide +kernel
theorem chunk003_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 24 12 = some ⟨560616230123478806854060382534173296,4017665564183981433573907761274699014⟩ := by decide +kernel
theorem chunk003_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 36 12 = some ⟨32082679973170615713285663923971439,238910874896364268270775958506792509⟩ := by decide +kernel
theorem chunk003_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 48 12 = some ⟨472989670933017300467700523934403,3960095044038045257738187755087415⟩ := by decide +kernel
theorem chunk003_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 60 12 = some ⟨1843113371515016160813168736049,19142016553034143432834582214806⟩ := by decide +kernel
theorem chunk003_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 72 12 = some ⟨2041000532773638504437777248,28202591720391672406150792287⟩ := by decide +kernel
theorem chunk003_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 84 12 = some ⟨654765668345168301294023,12507398096851360793274002⟩ := by decide +kernel
theorem chunk003_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 96 12 = some ⟨61077371014579337775,1643298193443422037470⟩ := by decide +kernel
theorem chunk003_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 108 12 = some ⟨1650201164925827,64932876610911391⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk003_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 96 12 12 chunk003_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 84 12 24 chunk003_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 72 12 36 chunk003_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 60 12 48 chunk003_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 48 12 60 chunk003_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 36 12 72 chunk003_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 24 12 84 chunk003_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 12 12 96 chunk003_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 3 0 12 108 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
