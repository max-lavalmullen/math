import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 0 12 = some ⟨-157803844783143138901282673515419759372,-15132339064179401277210725565770871129⟩ := by decide +kernel
theorem chunk014_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 12 12 = some ⟨-292173743882492421942302873320992496589,-37922876906218224786873540966797345597⟩ := by decide +kernel
theorem chunk014_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 24 12 = some ⟨-92084606488648701128184624304890289331,-7979294427194008961279782826669404678⟩ := by decide +kernel
theorem chunk014_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 36 12 = some ⟨-7533533267213716067530140825747826926,-370410432164796038263516439112633364⟩ := by decide +kernel
theorem chunk014_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 48 12 = some ⟨-222737356602666320966060087783443076,-6271753010204302847568733275990907⟩ := by decide +kernel
theorem chunk014_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 60 12 = some ⟨-2936405006638972136810646290523637,-48263423969037794596013478166976⟩ := by decide +kernel
theorem chunk014_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 72 12 = some ⟨-19025644017499317982569344685565,-186114915807188240934342249298⟩ := by decide +kernel
theorem chunk014_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 84 12 = some ⟨-62826197035506086029814409885,-371419644141121511149865358⟩ := by decide +kernel
theorem chunk014_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 96 12 = some ⟨-107847424451840520063727833,-383812751731501059345449⟩ := by decide +kernel
theorem chunk014_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 108 12 = some ⟨-96480477908536108231296,-208493676000704538765⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk014_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 96 12 12 chunk014_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 84 12 24 chunk014_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 72 12 36 chunk014_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 60 12 48 chunk014_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 48 12 60 chunk014_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 36 12 72 chunk014_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 24 12 84 chunk014_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 12 12 96 chunk014_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 14 0 12 108 chunk014_00 h01
  exact h00
theorem chunk015_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 0 12 = some ⟨-180931085487566643371336944341189775180,-13645215559102436979514899985152465909⟩ := by decide +kernel
theorem chunk015_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 12 12 = some ⟨-319467793802624341257500619098158533868,-38768079490746737605235387474939378085⟩ := by decide +kernel
theorem chunk015_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 24 12 = some ⟨-95752204801765649311559437454569331612,-8681045390051266246009005192422354635⟩ := by decide +kernel
theorem chunk015_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 36 12 = some ⟨-7174603316305553904283628983949013773,-382651410008743890098220533621911003⟩ := by decide +kernel
theorem chunk015_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 48 12 = some ⟨-189171652177022023100481560562889265,-5946282511771603478208876081503889⟩ := by decide +kernel
theorem chunk015_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 60 12 = some ⟨-2213645399102059669992859878363871,-41775716375686456974111974446681⟩ := by decide +kernel
theorem chunk015_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 72 12 = some ⟨-12773588210821367474876281436326,-146567786216200214046964673442⟩ := by decide +kernel
theorem chunk015_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 84 12 = some ⟨-37483834676700284702012710974,-265077500108632341687008578⟩ := by decide +kernel
theorem chunk015_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 96 12 = some ⟨-57214328740777762857492162,-250881724066792328400503⟩ := by decide +kernel
theorem chunk015_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 108 12 = some ⟨-45522998145820554073718,-123898928223964360152⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk015_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 96 12 12 chunk015_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 84 12 24 chunk015_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 72 12 36 chunk015_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 60 12 48 chunk015_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 48 12 60 chunk015_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 36 12 72 chunk015_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 24 12 84 chunk015_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 12 12 96 chunk015_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 15 0 12 108 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
