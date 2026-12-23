import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 0 12 = some ⟨-37342082503299596884426374326751160933,-5400741020824344476659373150908032640⟩ := by decide +kernel
theorem chunk026_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 12 12 = some ⟨-152381052235690023922084243729890545188,-32526330591641578163709310932076434564⟩ := by decide +kernel
theorem chunk026_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 24 12 = some ⟨-191575872893912357120464874933452585337,-47774188881535640426071646690592248916⟩ := by decide +kernel
theorem chunk026_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 36 12 = some ⟨-148177290848808552118817129054100869754,-36894945149300091872856914497882318837⟩ := by decide +kernel
theorem chunk026_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 48 12 = some ⟨-77013387537526967865831838343710192594,-17400506527005855116809335183073204630⟩ := by decide +kernel
theorem chunk026_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 60 12 = some ⟨-28434284053140570240679413929254743791,-5909512546705833101718551508448825491⟩ := by decide +kernel
theorem chunk026_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 72 12 = some ⟨-7864756100482247825486529639030452514,-1506724777305266134985411424915083451⟩ := by decide +kernel
theorem chunk026_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 84 12 = some ⟨-1691304517182184171961989066859760480,-298365412583700320052513524134638769⟩ := by decide +kernel
theorem chunk026_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 96 12 = some ⟨-291612299610401433316518429428568057,-47005684707853304305021948307998481⟩ := by decide +kernel
theorem chunk026_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 108 12 = some ⟨-41181420527995424266453713111371139,-6050062013221909644189317156787345⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk026_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 96 12 12 chunk026_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 84 12 24 chunk026_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 72 12 36 chunk026_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 60 12 48 chunk026_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 48 12 60 chunk026_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 36 12 72 chunk026_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 24 12 84 chunk026_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 12 12 96 chunk026_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 26 0 12 108 chunk026_00 h01
  exact h00
theorem chunk027_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 0 12 = some ⟨-39687130327409346901753941289157024132,-5044121659942342844210466174413882305⟩ := by decide +kernel
theorem chunk027_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 12 12 = some ⟨-160309601073699346513293184461934370373,-30838990371210400298028805622472984548⟩ := by decide +kernel
theorem chunk027_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 24 12 = some ⟨-198029366310126637857424026356462620665,-45556499325931949171352546939843585628⟩ := by decide +kernel
theorem chunk027_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 36 12 = some ⟨-150406660079080960530326701796551575740,-36558319598487357566027715777039114179⟩ := by decide +kernel
theorem chunk027_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 48 12 = some ⟨-77421664788571212981260643538485357300,-17548891693175642585665292640662802548⟩ := by decide +kernel
theorem chunk027_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 60 12 = some ⟨-28153836089399082594924635489798080835,-5960274217467297322603503354542107103⟩ := by decide +kernel
theorem chunk027_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 72 12 = some ⟨-7635310505990499747475057555957482792,-1501742288970898613884627499024623127⟩ := by decide +kernel
theorem chunk027_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 84 12 = some ⟨-1605761630858361427170317918676058419,-290446738691502668814908690682568677⟩ := by decide +kernel
theorem chunk027_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 96 12 = some ⟨-269789709505805988658254344320336056,-44769781589977748960139633292716904⟩ := by decide +kernel
theorem chunk027_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 108 12 = some ⟨-37188388766399951255826407695224352,-5600552996219761734975359238421976⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk027_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 96 12 12 chunk027_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 84 12 24 chunk027_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 72 12 36 chunk027_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 60 12 48 chunk027_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 48 12 60 chunk027_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 36 12 72 chunk027_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 24 12 84 chunk027_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 12 12 96 chunk027_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 27 0 12 108 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
