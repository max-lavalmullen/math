import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 0 12 = some ⟨1954300539139012038487995431218228400,7937190605521781249914257422804774812⟩ := by decide +kernel
theorem chunk050_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 12 12 = some ⟨9839083324422171891033159821562451798,29337835940368455490263452985121662628⟩ := by decide +kernel
theorem chunk050_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 24 12 = some ⟨11468462567625217756798153028910473159,31976454957079809244328197954127550344⟩ := by decide +kernel
theorem chunk050_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 36 12 = some ⟨4464721038512480981228907041588909029,11638987948334044263669268708171407180⟩ := by decide +kernel
theorem chunk050_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 48 12 = some ⟨765417150884612895090925200540598802,1760419959479474002247652005475514613⟩ := by decide +kernel
theorem chunk050_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 60 12 = some ⟨70344457374466584215788379766068337,149671094303869278143751407780536012⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk050_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 48 12 12 chunk050_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 36 12 24 chunk050_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 24 12 36 chunk050_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 12 12 48 chunk050_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 50 0 12 60 chunk050_00 h01
  exact h00
theorem chunk051_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 0 12 = some ⟨1639388693471730405295686627478069023,6847870870085278766141549199394987342⟩ := by decide +kernel
theorem chunk051_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 12 12 = some ⟨8545004124671130698727676771791294447,26412351696375344534952374438558043446⟩ := by decide +kernel
theorem chunk051_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 24 12 = some ⟨10287214527571889095070477002667351258,29844583382012602117104790056388311118⟩ := by decide +kernel
theorem chunk051_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 36 12 = some ⟨4035736306766386716831697061506158147,10974823504954131360759074981689101986⟩ := by decide +kernel
theorem chunk051_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 48 12 = some ⟨688000025353375339352033611738079030,1649810507867716848754873615260243657⟩ := by decide +kernel
theorem chunk051_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 60 12 = some ⟨63613011165092960205367186342307040,136675268629847473143833669894129375⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk051_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 48 12 12 chunk051_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 36 12 24 chunk051_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 24 12 36 chunk051_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 12 12 48 chunk051_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 51 0 12 60 chunk051_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
