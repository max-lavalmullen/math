import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 0 12 = some ⟨-178741066196262012759069598206539486715,4632322076704568172747188565193521561⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 12 12 = some ⟨-424927910258855863289595382386663800074,-50551738410092418472921224089634316586⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 24 12 = some ⟨-221571545197188020053814066205047292865,-64445290680757356804540604871000598812⟩ := by decide +kernel
theorem chunk026_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 36 12 = some ⟨-50412668938636577401877856872917602045,-17598198725831328398737262576695549051⟩ := by decide +kernel
theorem chunk026_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 48 12 = some ⟨-4849430565546973747755527057616419609,-432357752933352502006945928083612736⟩ := by decide +kernel
theorem chunk026_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 60 12 = some ⟨16977379936218658885759626219411635,579453974629156411828281495882448604⟩ := by decide +kernel
theorem chunk026_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 72 12 = some ⟨12979285515046467014725158165151764,99994693081088456107915371076091308⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk026_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 60 12 12 chunk026_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 48 12 24 chunk026_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 36 12 36 chunk026_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 24 12 48 chunk026_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 12 12 60 chunk026_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 0 12 72 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 0 12 = some ⟨-182015946839561467941072500725577706410,20318179291748963517090990113469426044⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 12 12 = some ⟨-428224974766989915453512340107171646223,-35058268745910643028439723026060169379⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 24 12 = some ⟨-231616508651143092249697995668753407288,-64485563888343608609824550976654964940⟩ := by decide +kernel
theorem chunk027_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 36 12 = some ⟨-53966827826585957258201694950478738209,-19885808219177055553691687510885406017⟩ := by decide +kernel
theorem chunk027_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 48 12 = some ⟨-5516753159010456813739354538153091471,-781429121318340621600661732728345491⟩ := by decide +kernel
theorem chunk027_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 60 12 = some ⟨-18741927726104483229920972546642576,503985065290125451218928526743550411⟩ := by decide +kernel
theorem chunk027_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 72 12 = some ⟨11333015924084846547730902548064435,91686886615874276987845909494994217⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk027_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 60 12 12 chunk027_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 48 12 24 chunk027_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 36 12 36 chunk027_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 24 12 48 chunk027_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 12 12 60 chunk027_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 0 12 72 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
