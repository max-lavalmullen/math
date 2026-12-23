import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk048_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 0 12 = some ⟨2727635557362108142277059659452717615,10499604164894836808276145859775642740⟩ := by decide +kernel
theorem chunk048_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 12 12 = some ⟨12856337408023564951641230901258550021,35860104907448914058554552836395900109⟩ := by decide +kernel
theorem chunk048_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 24 12 = some ⟨14122160513881813390985106463319979564,36615553106794342362507987541841442047⟩ := by decide +kernel
theorem chunk048_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 36 12 = some ⟨5410891975204313889523844902203090747,13068595121247918252803811902340065759⟩ := by decide +kernel
theorem chunk048_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 48 12 = some ⟨938740503223967662352720636230316307,2008687681196345426458395491206986498⟩ := by decide +kernel
theorem chunk048_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 60 12 = some ⟨83741298632671820861243913180120938,180442533652083259141043278445039623⟩ := by decide +kernel

theorem row048 : row 48 = some (R 48) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk048_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 48 12 12 chunk048_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 36 12 24 chunk048_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 24 12 36 chunk048_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 12 12 48 chunk048_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 48 0 12 60 chunk048_00 h01
  exact h00
theorem chunk049_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 0 12 = some ⟨2317244916458968696459366088591406278,9157504067366357847206009700875125900⟩ := by decide +kernel
theorem chunk049_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 12 12 = some ⟨11299903271252566244481158940014852816,32528348749207025647213110174695049529⟩ := by decide +kernel
theorem chunk049_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 24 12 = some ⟨12789722085048759337496837076212641970,34314320610868823725401010335060343618⟩ := by decide +kernel
theorem chunk049_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 36 12 = some ⟨4946818320643040351220554855892279279,12357490570234252639271149090660528207⟩ := by decide +kernel
theorem chunk049_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 48 12 = some ⟨852882223808633101476041500893208870,1883641210262282078445510899026505219⟩ := by decide +kernel
theorem chunk049_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 60 12 = some ⟨77515900998273689646921424400519247,164830207004592189838333078126449692⟩ := by decide +kernel

theorem row049 : row 49 = some (R 49) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk049_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 48 12 12 chunk049_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 36 12 24 chunk049_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 24 12 36 chunk049_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 12 12 48 chunk049_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 49 0 12 60 chunk049_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
