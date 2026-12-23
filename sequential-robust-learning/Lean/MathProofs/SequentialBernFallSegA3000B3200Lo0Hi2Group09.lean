import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 0 12 = some ⟨2102307064226975603117606371760498188,4860026090886476592457556349337347335⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 12 12 = some ⟨12217709583693215128543940916002619720,23574723316299439050193640954517246348⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 24 12 = some ⟨19282023607434931089419200308749343002,38411882961037663758790245928763641554⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 36 12 = some ⟨17513225115016029329589717228440532047,37674492091308227636207241405166339052⟩ := by decide +kernel
theorem chunk018_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 48 12 = some ⟨11738573111520169920983078743257975818,26325564796754381484696838654870991622⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk018_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 36 12 12 chunk018_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 24 12 24 chunk018_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 12 12 36 chunk018_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 0 12 48 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 0 12 = some ⟨2313795701849566746112626235848858927,5307632228871375698834157971413546697⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 12 12 = some ⟨13147444747075821751397915867179260092,25543444789808908915602940107094478208⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 24 12 = some ⟨20436197899071320043274004116158136130,40700483505574368105249501689206836507⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 36 12 = some ⟨18316440878830763232364710375602692424,39258443184384583405348128137777518693⟩ := by decide +kernel
theorem chunk019_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 48 12 = some ⟨12234981154473238829540158942565263914,27212052178507324137208408210925408623⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk019_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 36 12 12 chunk019_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 24 12 24 chunk019_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 12 12 36 chunk019_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 0 12 48 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
