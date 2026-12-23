import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 0 12 = some ⟨-387388466483360461153232538104087911,42800505934169163270916856213127727⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 12 12 = some ⟨-1752828573749878209728049777857310883,25981692303171117156655496232230762⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 24 12 = some ⟨-2477496477757920013435179252348741661,-14373010461195621208980562839011326⟩ := by decide +kernel
theorem chunk002_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 36 12 = some ⟨-1876759833847512519237701293329900583,-15831152176213001716109199799515759⟩ := by decide +kernel
theorem chunk002_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 48 12 = some ⟨-871823951831832208063778880295616669,-9174422179714690074061509794931919⟩ := by decide +kernel
theorem chunk002_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 60 12 = some ⟨-265243071557367497253951563259796050,-2721040906730143327083182802673514⟩ := by decide +kernel
theorem chunk002_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 72 12 = some ⟨-54778567253330706674307814138288788,-523398916257873618559624486573855⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk002_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 60 12 12 chunk002_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 48 12 24 chunk002_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 36 12 36 chunk002_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 24 12 48 chunk002_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 12 12 60 chunk002_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 0 12 72 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 0 12 = some ⟨-831460897871079263503235753497502636,11744353257091100663363300243133650⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 12 12 = some ⟨-3758881379293160025047939067001978207,-204824490079399011261267704179936221⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 24 12 = some ⟨-5252306371005132888873755651564013273,-339796280476779811729466611421804021⟩ := by decide +kernel
theorem chunk003_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 36 12 = some ⟨-3859603474843516046624521433878255324,-239452998264411036786369212693513760⟩ := by decide +kernel
theorem chunk003_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 48 12 = some ⟨-1738301095409178650231496213690962809,-101231876211712601283110322244127308⟩ := by decide +kernel
theorem chunk003_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 60 12 = some ⟨-508410035934819754045751345998350656,-26628439054216687273417996133281902⟩ := by decide +kernel
theorem chunk003_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 72 12 = some ⟨-99849865624819990388602434192704455,-4545282618962670254093365039794944⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk003_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 60 12 12 chunk003_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 48 12 24 chunk003_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 36 12 36 chunk003_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 24 12 48 chunk003_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 12 12 60 chunk003_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 0 12 72 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
