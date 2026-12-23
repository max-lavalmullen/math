import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 0 12 = some ⟨-213491096600270984280477101436321692455,-1410444360294409301378994590312141731⟩ := by decide +kernel
theorem chunk024_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 12 12 = some ⟨-411569263973950088013810764944060753081,-107699443594419808316492342204739996819⟩ := by decide +kernel
theorem chunk024_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 24 12 = some ⟨-136612541787751697066978514469977983981,-37572348734417733747658122899849891459⟩ := by decide +kernel
theorem chunk024_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 36 12 = some ⟨-14487222526815204384548830330680786450,1030652834800557656978686727633095230⟩ := by decide +kernel
theorem chunk024_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 48 12 = some ⟨-283484553135138716830265230374635100,1249909488717134191689491918315698513⟩ := by decide +kernel
theorem chunk024_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 60 12 = some ⟨11506684968972455414573657022514555,126256958002209769937316528399151550⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk024_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 48 12 12 chunk024_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 36 12 24 chunk024_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 24 12 36 chunk024_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 12 12 48 chunk024_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 24 0 12 60 chunk024_00 h01
  exact h00
theorem chunk025_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 0 12 = some ⟨-240181790093103779076686753627990393841,456039583693800480274937485499099046⟩ := by decide +kernel
theorem chunk025_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 12 12 = some ⟨-451846648982734349386890221306417346609,-117433497409903154954647093793507956001⟩ := by decide +kernel
theorem chunk025_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 24 12 = some ⟨-146501695932806452871416307689771945176,-45037173525183110121353630120955557352⟩ := by decide +kernel
theorem chunk025_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 36 12 = some ⟨-15148734299039355712918314736863252361,-11192227273939918339508769462169258⟩ := by decide +kernel
theorem chunk025_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 48 12 = some ⟨-238504415559996057680167680687845418,1132282898999096470053161026246296559⟩ := by decide +kernel
theorem chunk025_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 60 12 = some ⟨11991336008732362589302683314361295,117072150281802699478494139379427572⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk025_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 48 12 12 chunk025_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 36 12 24 chunk025_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 24 12 36 chunk025_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 12 12 48 chunk025_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 25 0 12 60 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
