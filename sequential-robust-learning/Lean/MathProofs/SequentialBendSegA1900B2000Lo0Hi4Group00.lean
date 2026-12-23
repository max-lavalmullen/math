import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 0 12 = some ⟨-266384844135009352913048253393148,15403756019656203814690185492010205⟩ := by decide +kernel
theorem chunk000_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 12 12 = some ⟨-1054971569950419698998706603146564,68786255735536330365351301905978369⟩ := by decide +kernel
theorem chunk000_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 24 12 = some ⟨-1316596473606173643348585647482880,83962861452179422568063912581943150⟩ := by decide +kernel
theorem chunk000_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 36 12 = some ⟨-1171152752333968627140149805066222,48958170169822769196493108432859744⟩ := by decide +kernel
theorem chunk000_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 48 12 = some ⟨-560954843548332760770845072969001,15965135117564015003965666123455261⟩ := by decide +kernel
theorem chunk000_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 60 12 = some ⟨-145464036113599742181378351902851,3086738484536864250764046646672042⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk000_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 48 12 12 chunk000_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 36 12 24 chunk000_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 24 12 36 chunk000_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 12 12 48 chunk000_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 0 12 60 chunk000_00 h01
  exact h00
theorem chunk001_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 0 12 = some ⟨8382496081416987884911064520464160,122600951250514827406818762305139606⟩ := by decide +kernel
theorem chunk001_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 12 12 = some ⟨41462592043489720195970366531246203,552500198107455093628919294772793343⟩ := by decide +kernel
theorem chunk001_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 24 12 = some ⟨45848995845905650846864887376705654,685491348954594871595774897830984649⟩ := by decide +kernel
theorem chunk001_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 36 12 = some ⟨20285669584043976734799635786162800,407382449560751571973142068655548417⟩ := by decide +kernel
theorem chunk001_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 48 12 = some ⟨4514825663474845636433340000731174,135198334722084216565584246097174021⟩ := by decide +kernel
theorem chunk001_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 60 12 = some ⟨531071689204428219727377838086166,26487641095770793141262990628564147⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk001_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 48 12 12 chunk001_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 36 12 24 chunk001_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 24 12 36 chunk001_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 12 12 48 chunk001_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 0 12 60 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
