import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 0 12 = some ⟨6854493717469408630556194186206857311,31155150920920696052140222563873258162⟩ := by decide +kernel
theorem chunk006_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 12 12 = some ⟨14643768841714224132158510691543653543,47178193047313723081162167690146181075⟩ := by decide +kernel
theorem chunk006_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 24 12 = some ⟨3141731361478714427168725251726686216,10382654504090810574053280203445403832⟩ := by decide +kernel
theorem chunk006_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 36 12 = some ⟨140714983785564235770769556193048032,593882429000456100167000852081137764⟩ := by decide +kernel
theorem chunk006_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 48 12 = some ⟨1662066040488396667035759268705019,9896653276385443515160810153238103⟩ := by decide +kernel
theorem chunk006_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 60 12 = some ⟨5602104342754737521050203118105,50091071312163328993106186418970⟩ := by decide +kernel
theorem chunk006_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 72 12 = some ⟨5432806022281305757427374928,73829414809357299616250015710⟩ := by decide +kernel
theorem chunk006_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 84 12 = some ⟨1556120458098436709957384,32671490442254675764045345⟩ := by decide +kernel
theorem chunk006_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 96 12 = some ⟨132896948264564954214,4368642615234136467434⟩ := by decide +kernel
theorem chunk006_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 108 12 = some ⟨3384071915460192,168103738021425668⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk006_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 96 12 12 chunk006_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 84 12 24 chunk006_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 72 12 36 chunk006_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 60 12 48 chunk006_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 48 12 60 chunk006_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 36 12 72 chunk006_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 24 12 84 chunk006_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 12 12 96 chunk006_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 6 0 12 108 chunk006_00 h01
  exact h00
theorem chunk007_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 0 12 = some ⟨10228292592751622703613383716204696155,40517875711020315368871546544268041880⟩ := by decide +kernel
theorem chunk007_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 12 12 = some ⟨20914816528347170532553131810906407334,57567173020358027288138947903768869439⟩ := by decide +kernel
theorem chunk007_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 24 12 = some ⟨4137656820864164294386470246981780654,12449496390867819509101596102956063228⟩ := by decide +kernel
theorem chunk007_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 36 12 = some ⟨175479137540994962810047722517232275,723229318956315775655638576925768708⟩ := by decide +kernel
theorem chunk007_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 48 12 = some ⟨2009031899230377857336466153468574,12215393918094473982756197709581137⟩ := by decide +kernel
theorem chunk007_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 60 12 = some ⟨6526359281129849632455458607150,60893179506802110862075570385036⟩ := by decide +kernel
theorem chunk007_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 72 12 = some ⟨6240046726165220177549911612,91522348085208502220056075695⟩ := by decide +kernel
theorem chunk007_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 84 12 = some ⟨1755548621842465970939829,40454405321683997952179772⟩ := by decide +kernel
theorem chunk007_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 96 12 = some ⟨148602755375179973706,5311240941256405985226⟩ := by decide +kernel
theorem chunk007_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 108 12 = some ⟨3719974359285531,204199654309181175⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk007_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 96 12 12 chunk007_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 84 12 24 chunk007_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 72 12 36 chunk007_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 60 12 48 chunk007_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 48 12 60 chunk007_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 36 12 72 chunk007_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 24 12 84 chunk007_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 12 12 96 chunk007_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 7 0 12 108 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
