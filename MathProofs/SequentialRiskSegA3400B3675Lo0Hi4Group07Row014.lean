import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 0 12 = some ⟨1220350926077188199429266003007459048,4060502139486966560210879080264765358⟩ := by decide +kernel
theorem chunk014_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 12 12 = some ⟨9020254515929097386905550403377168860,20561628115211084049171104763822383468⟩ := by decide +kernel
theorem chunk014_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 24 12 = some ⟨19430335018744843645079055395475135872,38799625930514594490492758322302518088⟩ := by decide +kernel
theorem chunk014_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 36 12 = some ⟨24935787989019199428084463265928467714,47358487892749384641709179704313132525⟩ := by decide +kernel
theorem chunk014_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 48 12 = some ⟨23520907354635134496319029471179564741,43421999852345887959265704667448097285⟩ := by decide +kernel
theorem chunk014_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 60 12 = some ⟨17604336245421474053101323189764552862,32062172536781968777733986340940215844⟩ := by decide +kernel
theorem chunk014_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 72 12 = some ⟨10868193427543382777895082456328776614,19797028888267710584323940435918723802⟩ := by decide +kernel
theorem chunk014_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 84 12 = some ⟨5676837777019008461068879661476084746,10499835154533003926978037590708619405⟩ := by decide +kernel
theorem chunk014_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 96 12 = some ⟨2546451476154678449343789903281077608,4830306394867179050881245350740859640⟩ := by decide +kernel
theorem chunk014_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 108 12 = some ⟨990606103812586908288307978714564959,1947269267951030541252577303847603055⟩ := by decide +kernel
theorem chunk014_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 120 12 = some ⟨336866139969004679437889229150423735,692501785192663275566913628180722917⟩ := by decide +kernel
theorem chunk014_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 132 12 = some ⟨100723329396594189200357752747207623,217705659458775111699386777766947695⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk014_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 120 12 12 chunk014_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 108 12 24 chunk014_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 96 12 36 chunk014_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 84 12 48 chunk014_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 72 12 60 chunk014_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 60 12 72 chunk014_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 48 12 84 chunk014_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 36 12 96 chunk014_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 24 12 108 chunk014_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 12 12 120 chunk014_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 14 0 12 132 chunk014_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
