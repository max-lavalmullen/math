import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 0 12 = some ⟨19052364961388080054305009105768633140,52563182614591256564561987896657756810⟩ := by decide +kernel
theorem chunk026_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 12 12 = some ⟨71107582721659618640862339139300698782,120586896363742882259608968472874947282⟩ := by decide +kernel
theorem chunk026_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 24 12 = some ⟨56034372885131108347760507152601338543,79080132930011475581445437107887784249⟩ := by decide +kernel
theorem chunk026_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 36 12 = some ⟨18278265575409798654381416816772078544,29099611454821433447408322001441544206⟩ := by decide +kernel
theorem chunk026_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 48 12 = some ⟨3083625981913515348866551034392502081,6256338770899932718530736807974391161⟩ := by decide +kernel
theorem chunk026_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 60 12 = some ⟨304823352223011832278566774586059207,784896367729611200273173820591294321⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk026_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 48 12 12 chunk026_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 36 12 24 chunk026_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 24 12 36 chunk026_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 12 12 48 chunk026_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 26 0 12 60 chunk026_00 h01
  exact h00
theorem chunk027_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 0 12 = some ⟨18835217049823484589836317113054031491,52145646488234600788874323768280277302⟩ := by decide +kernel
theorem chunk027_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 12 12 = some ⟨69727135569984755851086729602989525703,119186273687255993838915108109076141971⟩ := by decide +kernel
theorem chunk027_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 24 12 = some ⟨55126248112339185762166544676509666096,78478937221583035743570086080363391126⟩ := by decide +kernel
theorem chunk027_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 36 12 = some ⟨18167656934213958341198685775037369548,28563731065940520689958969943451387002⟩ := by decide +kernel
theorem chunk027_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 48 12 = some ⟨3038953849938250842936927568540056533,6110859667399868676902475415803866093⟩ := by decide +kernel
theorem chunk027_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 60 12 = some ⟨296510037530328853555816844887344969,760841715178723264281692083291654530⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk027_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 48 12 12 chunk027_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 36 12 24 chunk027_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 24 12 36 chunk027_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 12 12 48 chunk027_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 27 0 12 60 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
