import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk056_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 0 12 = some ⟨-33410657197275662285274938124183745932,7447403741643855150106872177643047193⟩ := by decide +kernel
theorem chunk056_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 12 12 = some ⟨-110591631899471533619637555024833433369,1458438654325213202044041823874886486⟩ := by decide +kernel
theorem chunk056_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 24 12 = some ⟨-120400125240222866345052952972134358642,-27929090233067433702729878841917704984⟩ := by decide +kernel
theorem chunk056_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 36 12 = some ⟨-93129604933720550643253427300993723912,-43883547394829326435473321872488660962⟩ := by decide +kernel
theorem chunk056_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 48 12 = some ⟨-48792712987705312882797008666422623423,-30049258356842417724757841376887613395⟩ := by decide +kernel

theorem row056 : row 56 = some (R 56) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk056_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 36 12 12 chunk056_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 24 12 24 chunk056_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 12 12 36 chunk056_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 0 12 48 chunk056_00 h01
  exact h00
theorem chunk057_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 0 12 = some ⟨-31926103386218140040591319997086228490,10850378471454503709310246784013955294⟩ := by decide +kernel
theorem chunk057_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 12 12 = some ⟨-101857069761809396133907061860806159106,12963475614956369103097495470180486763⟩ := by decide +kernel
theorem chunk057_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 24 12 = some ⟨-111729839110474259200790478043433948652,-19778417161988399674207924226760081600⟩ := by decide +kernel
theorem chunk057_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 36 12 = some ⟨-91098681574444218396635750362566761433,-41381859932453130654189700140326023114⟩ := by decide +kernel
theorem chunk057_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 48 12 = some ⟨-49802745713754921784201451910098679497,-30224502018173191743654477367972564290⟩ := by decide +kernel

theorem row057 : row 57 = some (R 57) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk057_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 36 12 12 chunk057_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 24 12 24 chunk057_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 12 12 36 chunk057_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 0 12 48 chunk057_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
