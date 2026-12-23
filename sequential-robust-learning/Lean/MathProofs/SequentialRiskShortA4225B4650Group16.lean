import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 0 12 = some ⟨1646516604601237734535724614750239861,10970466540378182996758696668012125151⟩ := by decide +kernel
theorem chunk032_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 12 12 = some ⟨4925325309376735154938403527199052900,24708461305152808770072823083973874694⟩ := by decide +kernel
theorem chunk032_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 24 12 = some ⟨1407665662532544376245485936026013927,5726031879747172590194178558619799136⟩ := by decide +kernel
theorem chunk032_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 36 12 = some ⟨71755084760377641242627559376135185,219356390861647698652034604106064074⟩ := by decide +kernel
theorem chunk032_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 48 12 = some ⟨635731721536459235786058584480249,3438803699120879369564985424848769⟩ := by decide +kernel
theorem chunk032_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 60 12 = some ⟨1595091807932408455563131670381,17621852980035966438468841920123⟩ := by decide +kernel
theorem chunk032_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 72 12 = some ⟨1235064031937408709242436494,27354719388795017861429504255⟩ := by decide +kernel
theorem chunk032_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 84 12 = some ⟨286809904787713121857812,13098442471995624200350648⟩ := by decide +kernel
theorem chunk032_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 96 12 = some ⟨20309730238564162339,1896959097066763947929⟩ := by decide +kernel
theorem chunk032_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 108 12 = some ⟨442772203972789,83794586907242865⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk032_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 96 12 12 chunk032_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 84 12 24 chunk032_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 72 12 36 chunk032_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 60 12 48 chunk032_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 48 12 60 chunk032_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 36 12 72 chunk032_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 24 12 84 chunk032_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 12 12 96 chunk032_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 32 0 12 108 chunk032_00 h01
  exact h00
theorem chunk033_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 0 12 = some ⟨1213002445553146699939342910125308678,8766441957323690564824411711322416360⟩ := by decide +kernel
theorem chunk033_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 12 12 = some ⟨3873991335457277182725491136804571645,21478219513591860891173069809011720066⟩ := by decide +kernel
theorem chunk033_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 24 12 = some ⟨1135068343910222158439413376462511590,5144425530440227481087654938943336715⟩ := by decide +kernel
theorem chunk033_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 36 12 = some ⟨57782640423278766739774810866690081,191171216311636096221832944274143822⟩ := by decide +kernel
theorem chunk033_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 48 12 = some ⟨539171278974750480665375746463354,2884483619203283498755832372229346⟩ := by decide +kernel
theorem chunk033_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 60 12 = some ⟨1364709393409749331456370707453,14766760427409951917456902134398⟩ := by decide +kernel
theorem chunk033_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 72 12 = some ⟨1025735276137574599929324731,23132736897433034226391058575⟩ := by decide +kernel
theorem chunk033_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 84 12 = some ⟨240298174634441515815077,11223245091418864437051411⟩ := by decide +kernel
theorem chunk033_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 96 12 = some ⟨16971447048522211912,1629012571441910122439⟩ := by decide +kernel
theorem chunk033_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 108 12 = some ⟨358473025431898,72552302681630763⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk033_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 96 12 12 chunk033_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 84 12 24 chunk033_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 72 12 36 chunk033_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 60 12 48 chunk033_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 48 12 60 chunk033_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 36 12 72 chunk033_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 24 12 84 chunk033_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 12 12 96 chunk033_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 33 0 12 108 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
