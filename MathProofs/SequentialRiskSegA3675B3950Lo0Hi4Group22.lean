import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 0 12 = some ⟨4944463869972239340545331979835451461,17223445476836001070116676237656681257⟩ := by decide +kernel
theorem chunk044_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 12 12 = some ⟨20818938065927589380883361722342770387,51211600627431145773008106271002533704⟩ := by decide +kernel
theorem chunk044_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 24 12 = some ⟨20574909878949294432933340936751835636,46378366541380554746034189234571364406⟩ := by decide +kernel
theorem chunk044_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 36 12 = some ⟨7719718858226566367592478150766236371,16144334280881855309979881267619359910⟩ := by decide +kernel
theorem chunk044_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 48 12 = some ⟨1353909197051624353433400348925652353,2577541927079756872833639499990860860⟩ := by decide +kernel
theorem chunk044_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 60 12 = some ⟨114944408546354373733162627352692523,261973844886215907579032963129344319⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk044_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 48 12 12 chunk044_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 36 12 24 chunk044_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 24 12 36 chunk044_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 12 12 48 chunk044_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 44 0 12 60 chunk044_00 h01
  exact h00
theorem chunk045_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 0 12 = some ⟨4294408056202518370587352517555279369,15344336928330837058933230198584538818⟩ := by decide +kernel
theorem chunk045_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 12 12 = some ⟨18601474262761209177203207350318585975,47099924513263330647900371049162621650⟩ := by decide +kernel
theorem chunk045_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 24 12 = some ⟨18850582450832806374135869215142942592,43847004419075925027919937839176679333⟩ := by decide +kernel
theorem chunk045_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 36 12 = some ⟨7114660322665731358322243205095590597,15347939774435395874805967749278958393⟩ := by decide +kernel
theorem chunk045_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 48 12 = some ⟨1246010237817902407982073101907231567,2423204541687753457755010097405175224⟩ := by decide +kernel
theorem chunk045_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 60 12 = some ⟨106796460385387343594560836640162618,239131748571314663899041726684955030⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk045_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 48 12 12 chunk045_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 36 12 24 chunk045_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 24 12 36 chunk045_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 12 12 48 chunk045_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 45 0 12 60 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
