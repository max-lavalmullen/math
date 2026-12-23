import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 0 12 = some ⟨516935764698689174027755835179794667,11846622329136672339359395295625433322⟩ := by decide +kernel
theorem chunk024_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 12 12 = some ⟨1084160960979651216461960828501242800,13887321425732308862626405549052711176⟩ := by decide +kernel
theorem chunk024_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 24 12 = some ⟨108506346580943915178186589323569502,637886754755697464801428209938471609⟩ := by decide +kernel
theorem chunk024_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 36 12 = some ⟨468907805767954468187332516188800,4409050793774441279072303758699123⟩ := by decide +kernel
theorem chunk024_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 48 12 = some ⟨129556648808087420764881618326,5789492737256742236001101158318⟩ := by decide +kernel
theorem chunk024_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 60 12 = some ⟨3957402908770216437338733,856381874012982413889226936⟩ := by decide +kernel
theorem chunk024_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 72 12 = some ⟨13012675552246214698,13835701189871177373288⟩ := by decide +kernel
theorem chunk024_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 84 12 = some ⟨4690286718435,24422883829581661⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk024_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 72 12 12 chunk024_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 60 12 24 chunk024_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 48 12 36 chunk024_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 36 12 48 chunk024_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 24 12 60 chunk024_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 12 12 72 chunk024_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 24 0 12 84 chunk024_00 h01
  exact h00
theorem chunk025_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 0 12 = some ⟨313616381634075375516965997034709862,8802096395183045600941606126078738661⟩ := by decide +kernel
theorem chunk025_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 12 12 = some ⟨719333067123202886975729598985073199,11401212226558852820710120611918108862⟩ := by decide +kernel
theorem chunk025_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 24 12 = some ⟨75821820500099192973048458905221467,528548613209835219725859599130728192⟩ := by decide +kernel
theorem chunk025_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 36 12 = some ⟨392184614995529184442367738941735,3233526498660839635113935054863586⟩ := by decide +kernel
theorem chunk025_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 48 12 = some ⟨108757376422133255515140039272,4435418759952118349676622225858⟩ := by decide +kernel
theorem chunk025_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 60 12 = some ⟨3296805555071403036179542,688430262458898935788025370⟩ := by decide +kernel
theorem chunk025_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 72 12 = some ⟨11245965709723868284,11923931605997260725687⟩ := by decide +kernel
theorem chunk025_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 84 12 = some ⟨4037844190904,22044829259789788⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk025_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 72 12 12 chunk025_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 60 12 24 chunk025_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 48 12 36 chunk025_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 36 12 48 chunk025_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 24 12 60 chunk025_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 12 12 72 chunk025_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 25 0 12 84 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
