import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 0 12 = some ⟨-5807263194868439917419681321731798,3530499922172073266393821103502645⟩ := by decide +kernel
theorem chunk000_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 12 12 = some ⟨-30580965070818206991500143773926127,18893752399885375205927018861838657⟩ := by decide +kernel
theorem chunk000_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 24 12 = some ⟨-59581277190331844355320588598049806,36760891550739982449416206219475001⟩ := by decide +kernel
theorem chunk000_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 36 12 = some ⟨-72301212746092133703824259058272290,44617558845006207493404001950115839⟩ := by decide +kernel
theorem chunk000_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 48 12 = some ⟨-64080075340652278013492007338354362,39849839120919164514930273620288422⟩ := by decide +kernel
theorem chunk000_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 60 12 = some ⟨-44190775945528784556153319520686754,27430824996669082202890745453237979⟩ := by decide +kernel
theorem chunk000_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 72 12 = some ⟨-24312857666186790188147426002410849,15094869462327819323398587619743829⟩ := by decide +kernel
theorem chunk000_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 84 12 = some ⟨-10930382554119598336811945510397170,6807215185951504766751768118994027⟩ := by decide +kernel
theorem chunk000_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 96 12 = some ⟨-4047120942715618046033025884803261,2527467059111772273915960133629905⟩ := by decide +kernel
theorem chunk000_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 108 12 = some ⟨-1245592377549034082225569352760522,778296551242050033344274905711670⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk000_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 96 12 12 chunk000_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 84 12 24 chunk000_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 72 12 36 chunk000_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 60 12 48 chunk000_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 48 12 60 chunk000_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 36 12 72 chunk000_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 24 12 84 chunk000_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 12 12 96 chunk000_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 0 0 12 108 chunk000_00 h01
  exact h00
theorem chunk001_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 0 12 = some ⟨-34080337138401913708675988680464012,14691960400494284426325934831522730⟩ := by decide +kernel
theorem chunk001_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 12 12 = some ⟨-175082044255108914200853222559348678,65054902113130458032703016805073927⟩ := by decide +kernel
theorem chunk001_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 24 12 = some ⟨-335106825382784299938001403470982039,115502117263732384325774438706424500⟩ := by decide +kernel
theorem chunk001_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 36 12 = some ⟨-406673664895593765158474516919290969,133782392961160485005601029939597774⟩ := by decide +kernel
theorem chunk001_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 48 12 = some ⟨-359023537002325932987145922747296664,116693295802209060674719782414382685⟩ := by decide +kernel
theorem chunk001_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 60 12 = some ⟨-246316119286572196260012715228140375,79376340083984427431637878898859662⟩ := by decide +kernel
theorem chunk001_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 72 12 = some ⟨-135639473213721105708849816802463192,42824263141640658314721908602918250⟩ := by decide +kernel
theorem chunk001_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 84 12 = some ⟨-60894609807071126794970993465555712,19272296293108871994219700361048283⟩ := by decide +kernel
theorem chunk001_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 96 12 = some ⟨-22451057709250501117310591063869792,7075841236897286045861920326013134⟩ := by decide +kernel
theorem chunk001_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 108 12 = some ⟨-6908275098065951586678660352121747,2168088547492126123521912810052844⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk001_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 96 12 12 chunk001_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 84 12 24 chunk001_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 72 12 36 chunk001_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 60 12 48 chunk001_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 48 12 60 chunk001_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 36 12 72 chunk001_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 24 12 84 chunk001_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 12 12 96 chunk001_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 1 0 12 108 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
