import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 0 12 = some ⟨1366979399075197120045316837769898360,5878361130002486030790255607680760555⟩ := by decide +kernel
theorem chunk052_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 12 12 = some ⟨7403162586870104318678874546592383981,23588686831464445405480159261351480417⟩ := by decide +kernel
theorem chunk052_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 24 12 = some ⟨9220581934382827567133055866068990776,27590566412014488602428389212455423086⟩ := by decide +kernel
theorem chunk052_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 36 12 = some ⟨3652890695403548069780985299062464786,10232315116776131376882872347490955638⟩ := by decide +kernel
theorem chunk052_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 48 12 = some ⟨620248745316732768189029464310992385,1527487269662981965695922818671145824⟩ := by decide +kernel
theorem chunk052_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 60 12 = some ⟨57386613166428713270008425085438632,123901813488091097287465594141120468⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk052_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 48 12 12 chunk052_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 36 12 24 chunk052_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 24 12 36 chunk052_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 12 12 48 chunk052_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 52 0 12 60 chunk052_00 h01
  exact h00
theorem chunk053_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 0 12 = some ⟨1131880858877061327841333735541235960,5019765380039762543725852773053788362⟩ := by decide +kernel
theorem chunk053_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 12 12 = some ⟨6370951720214682333917868322747294578,21068120128008544911487772185000949592⟩ := by decide +kernel
theorem chunk053_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 24 12 = some ⟨8222456729505038474029844350468955937,25593962451909654750322703400056884911⟩ := by decide +kernel
theorem chunk053_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 36 12 = some ⟨3287846860897788637096786553009640782,9615385528117313313975017495864142447⟩ := by decide +kernel
theorem chunk053_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 48 12 = some ⟨555682714634312867699983983157302327,1425013001082476056565157753036539372⟩ := by decide +kernel
theorem chunk053_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 60 12 = some ⟨51565023868466645082654484774485881,113770213609446725536718907788033070⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk053_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 48 12 12 chunk053_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 36 12 24 chunk053_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 24 12 36 chunk053_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 12 12 48 chunk053_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 53 0 12 60 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
