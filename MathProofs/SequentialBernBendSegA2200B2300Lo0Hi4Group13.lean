import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 0 12 = some ⟨-117993971031736523303901647603003976648,7732600877595478072012145466438670935⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 12 12 = some ⟨-276000810660544060876079979825774294701,-40890882025951676335826235360727072560⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 24 12 = some ⟨-166625969428815940649901249473065037121,-58760592339361203954885903404768730903⟩ := by decide +kernel
theorem chunk026_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 36 12 = some ⟨-44636418744654236562407490874383703835,-19345105674753922204359565234455861664⟩ := by decide +kernel
theorem chunk026_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 48 12 = some ⟨-5012329797174175110479891254591589205,-1256557789699362641855976782787608069⟩ := by decide +kernel
theorem chunk026_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 60 12 = some ⟨-9200991723135893464505639672803124,375360925246334010681921564905939531⟩ := by decide +kernel
theorem chunk026_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 72 12 = some ⟨15594829555950665335974406501682642,91315352468337428096684788180249590⟩ := by decide +kernel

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
theorem chunk027_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 0 12 = some ⟨-111900568396621708361084163015407120915,24013091493195349939645078465470354546⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 12 12 = some ⟨-259087582574063828803641857390822077450,-19532140816130265080353031506508856778⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 24 12 = some ⟨-168251417094032563948563231645951279280,-56087632729242771074320187414611695885⟩ := by decide +kernel
theorem chunk027_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 36 12 = some ⟨-48212913364371905705736800122389153097,-20976844617109791516988311294101784516⟩ := by decide +kernel
theorem chunk027_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 48 12 = some ⟨-5741132124286105599147663524009115578,-1589312087157582259443430720786560686⟩ := by decide +kernel
theorem chunk027_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 60 12 = some ⟨-65873350098295789872844691078843756,283010675214447451613695412476926733⟩ := by decide +kernel
theorem chunk027_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 72 12 = some ⟨13301180295239289262083489677752301,81562243238443458803051298318633799⟩ := by decide +kernel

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

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
