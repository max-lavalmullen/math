import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk037_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 0 12 = some ⟨6330056527398349246982115453953772498,18868435670120570330683243181831880562⟩ := by decide +kernel
theorem chunk037_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 12 12 = some ⟨40099636832601016542529005419266322240,80557359600700159018120328765264514210⟩ := by decide +kernel
theorem chunk037_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 24 12 = some ⟨73966560805027871848513192786291999758,119929878446357055815037877959771223591⟩ := by decide +kernel
theorem chunk037_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 36 12 = some ⟨82809107609215388409391991290268325290,118525030329658549836385571179667365113⟩ := by decide +kernel
theorem chunk037_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 48 12 = some ⟨69441542620515959087239048923680728273,91964316770077150092170231137664138766⟩ := by decide +kernel
theorem chunk037_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 60 12 = some ⟨46502763207143666599593026215220211873,59113027869092987413101838040156376882⟩ := by decide +kernel
theorem chunk037_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 72 12 = some ⟨24554145322313527391765210254674782053,33735544853007461038995490116109742242⟩ := by decide +kernel
theorem chunk037_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 84 12 = some ⟨10858801628227217281678139991654199106,16543112200854624286971608991458106734⟩ := by decide +kernel
theorem chunk037_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 96 12 = some ⟨4121257525227916809232180086700180700,6970490571306341154711044969995121603⟩ := by decide +kernel
theorem chunk037_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 108 12 = some ⟨1355469785878722068414380584106696416,2543561369579113098977561018111350265⟩ := by decide +kernel
theorem chunk037_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 120 12 = some ⟨390668124145315084258404557399707290,811396776716159776025690011498532659⟩ := by decide +kernel
theorem chunk037_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 132 12 = some ⟨98998783792227611537218563033413905,227383540111862763973623883023868734⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk037_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 120 12 12 chunk037_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 108 12 24 chunk037_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 96 12 36 chunk037_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 84 12 48 chunk037_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 72 12 60 chunk037_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 60 12 72 chunk037_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 48 12 84 chunk037_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 36 12 96 chunk037_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 24 12 108 chunk037_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 12 12 120 chunk037_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 37 0 12 132 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
