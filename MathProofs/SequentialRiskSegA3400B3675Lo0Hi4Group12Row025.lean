import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk025_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 0 12 = some ⟨4477485698428949188011254304380127140,13162354632082824691573727493927804555⟩ := by decide +kernel
theorem chunk025_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 12 12 = some ⟨30669840660589203828036784595791111647,61351703700573161745607831971932509150⟩ := by decide +kernel
theorem chunk025_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 24 12 = some ⟨61092137468467513173458439135712896920,99253778909339430025492865637935084102⟩ := by decide +kernel
theorem chunk025_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 36 12 = some ⟨72885430370807656445606570462372067128,102313004747931620668065338730725553970⟩ := by decide +kernel
theorem chunk025_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 48 12 = some ⟨61282532642008291611815975888893087759,83735535981753000243416142146564351209⟩ := by decide +kernel
theorem chunk025_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 60 12 = some ⟨40568396835597870364560581926355641304,57466652054131572315716700090184496326⟩ := by decide +kernel
theorem chunk025_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 72 12 = some ⟨22338705468300037586258268098195511735,33519107044385970386883136930018201381⟩ := by decide +kernel
theorem chunk025_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 84 12 = some ⟨10518417402633005447401683390856791844,16878203157052186315994117485726721759⟩ := by decide +kernel
theorem chunk025_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 96 12 = some ⟨4271527367234164087337930832419256029,7395254968833074796835645974547197887⟩ := by decide +kernel
theorem chunk025_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 108 12 = some ⟨1514416705843002039350349005066335893,2840564567472744951731826778360444209⟩ := by decide +kernel
theorem chunk025_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 120 12 = some ⟨470483122525267279584488825508226070,958759853350129557428923655907284326⟩ := by decide +kernel
theorem chunk025_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 132 12 = some ⟨129069058030024712774433088779519419,285558080068854185374385143812639288⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk025_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 120 12 12 chunk025_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 108 12 24 chunk025_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 96 12 36 chunk025_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 84 12 48 chunk025_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 72 12 60 chunk025_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 60 12 72 chunk025_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 48 12 84 chunk025_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 36 12 96 chunk025_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 24 12 108 chunk025_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 12 12 120 chunk025_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 25 0 12 132 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
