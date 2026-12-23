import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 0 12 = some ⟨-36122849928285049393129807231276988813,1565649299698148278342677858579443994⟩ := by decide +kernel
theorem chunk054_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 12 12 = some ⟨-126075359211292098014322346342252603341,-15315964305570375736432657984165913256⟩ := by decide +kernel
theorem chunk054_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 24 12 = some ⟨-134799791110641701962682148969611477214,-41513344347924512206588383122474761957⟩ := by decide +kernel
theorem chunk054_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 36 12 = some ⟨-95982911026142459387397481059806702517,-47718175450812088559948433082439948134⟩ := by decide +kernel
theorem chunk054_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 48 12 = some ⟨-46860305325476804247113567783088314045,-29334677300318466336831467443429792461⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk054_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 36 12 12 chunk054_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 24 12 24 chunk054_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 12 12 36 chunk054_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 0 12 48 chunk054_00 h01
  exact h00
theorem chunk055_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 0 12 = some ⟨-34745430066459364157691864598088886046,4311112076220634570384511587216394944⟩ := by decide +kernel
theorem chunk055_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 12 12 = some ⟨-118625195851081329566930879953161141060,-7792496166899783138373657734653600740⟩ := by decide +kernel
theorem chunk055_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 24 12 = some ⟨-127809851006753332822407972112892990839,-35316654757932718477909407419896610339⟩ := by decide +kernel
theorem chunk055_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 36 12 = some ⟨-94587885660621665392356586066270519368,-46121282849025578780289732588274227816⟩ := by decide +kernel
theorem chunk055_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 48 12 = some ⟨-47760790188573541375991694615304133208,-29828528451818701369004931344508666056⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk055_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 36 12 12 chunk055_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 24 12 24 chunk055_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 12 12 36 chunk055_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 0 12 48 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
