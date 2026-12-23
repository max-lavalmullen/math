import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 0 12 = some ⟨19206419610862086197303551119562009132,58962252907461340627976643239307042106⟩ := by decide +kernel
theorem chunk018_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 12 12 = some ⟨56429446948788202463113769038665721217,107894262093865828232026902090544930786⟩ := by decide +kernel
theorem chunk018_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 24 12 = some ⟨31275422687394199278415251874372310625,52808681403667970564771768640587414632⟩ := by decide +kernel
theorem chunk018_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 36 12 = some ⟨5660970446377991114862622005026116412,12351622198780924870575554462002069607⟩ := by decide +kernel
theorem chunk018_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 48 12 = some ⟨429682978485831914073820364666243049,1379970706375107520477993843564667795⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk018_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 36 12 12 chunk018_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 24 12 24 chunk018_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 12 12 36 chunk018_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 18 0 12 48 chunk018_00 h01
  exact h00
theorem chunk019_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 0 12 = some ⟨17611547487752365805063952749910167335,54796703370339147240772918358699375496⟩ := by decide +kernel
theorem chunk019_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 12 12 = some ⟨51663174675051853504519922948322867782,102419692449046686799182192352550037300⟩ := by decide +kernel
theorem chunk019_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 24 12 = some ⟨29085365875772603004674842361703886886,51063272284134724474235249720600948491⟩ := by decide +kernel
theorem chunk019_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 36 12 = some ⟨5425010176732417143312683201455234663,11627781329632289956329218261799713537⟩ := by decide +kernel
theorem chunk019_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 48 12 = some ⟨405316059807619584104690656678302519,1288449337741319785246927546211561396⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk019_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 36 12 12 chunk019_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 24 12 24 chunk019_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 12 12 36 chunk019_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 19 0 12 48 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
