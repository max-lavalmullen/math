import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 0 12 = some ⟨-252003795678063135514544682243960671785,14170470373445777410481187223911667568⟩ := by decide +kernel
theorem chunk026_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 12 12 = some ⟨-436888757436837898919980502669573188688,-106153145385827548285738059897780751755⟩ := by decide +kernel
theorem chunk026_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 24 12 = some ⟨-144041760283722388144877114689065994983,-52370781947218139833700445170600292579⟩ := by decide +kernel
theorem chunk026_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 36 12 = some ⟨-15538375865077324644279554921438229499,-2349322546401375431517245945785507087⟩ := by decide +kernel
theorem chunk026_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 48 12 = some ⟨-158210498756369651730714650900549741,854900193373754513072250259945228536⟩ := by decide +kernel
theorem chunk026_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 60 12 = some ⟨14980961078300992419196604220634539,111969702052239610969348936028011132⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk026_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 48 12 12 chunk026_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 36 12 24 chunk026_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 24 12 36 chunk026_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 12 12 48 chunk026_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 0 12 60 chunk026_00 h01
  exact h00
theorem chunk027_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 0 12 = some ⟨-268589171547611525952236233184688064586,24174565689455729444751541337760388139⟩ := by decide +kernel
theorem chunk027_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 12 12 = some ⟨-455411287798341172755998455658489594915,-103149325225692406378589109644160123284⟩ := by decide +kernel
theorem chunk027_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 24 12 = some ⟨-153906431101126628180036863013504229027,-57863354463553483685500395941947693182⟩ := by decide +kernel
theorem chunk027_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 36 12 = some ⟨-16859500253743706723829780518217895485,-3342912989146862228660362109942674061⟩ := by decide +kernel
theorem chunk027_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 48 12 = some ⟨-183960837709650717797278135299717036,722822806959462834981124464715183146⟩ := by decide +kernel
theorem chunk027_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 60 12 = some ⟨13958500901367552489147966392305745,103431211042840938899406480621399542⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk027_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 48 12 12 chunk027_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 36 12 24 chunk027_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 24 12 36 chunk027_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 12 12 48 chunk027_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 0 12 60 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
