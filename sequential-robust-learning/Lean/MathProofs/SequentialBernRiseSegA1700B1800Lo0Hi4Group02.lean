import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 0 12 = some ⟨-1538987373473628976844217153500295800,-65825767231600049702478425942468757⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 12 12 = some ⟨-6819558628352256008546222141980797376,-750236785014335257478680807852025131⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 24 12 = some ⟨-9324054045006303853730977525864150275,-1086987887622673609502960728003979576⟩ := by decide +kernel
theorem chunk004_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 36 12 = some ⟨-6628246435036579314429216685341921728,-726844385663449176952096693092535212⟩ := by decide +kernel
theorem chunk004_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 48 12 = some ⟨-2855714728649978868025400587053889830,-281200502905776647980500644201500626⟩ := by decide +kernel
theorem chunk004_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 60 12 = some ⟨-792286470090406051682430277825447325,-68653617625795736912751254686191080⟩ := by decide +kernel
theorem chunk004_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 72 12 = some ⟨-146650123408345212935666892506984704,-11074480934752455735047645833113342⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk004_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 60 12 12 chunk004_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 48 12 24 chunk004_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 36 12 36 chunk004_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 24 12 48 chunk004_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 12 12 60 chunk004_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 0 12 72 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 0 12 = some ⟨-2521786021866217229691893420539138196,-222611137458268751562113350932320935⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 12 12 = some ⟨-11023537752651769164149444534211964270,-1751457419056535136589316461091586385⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 24 12 = some ⟨-14674493873685810417460468137560846324,-2371816172838863267313912258007047640⟩ := by decide +kernel
theorem chunk005_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 36 12 = some ⟨-10048286011318323352055529628474569147,-1479672457737094039611539852591217920⟩ := by decide +kernel
theorem chunk005_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 48 12 = some ⟨-4106869188571808475934443856671691444,-539150490411355356820176935078488414⟩ := by decide +kernel
theorem chunk005_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 60 12 = some ⟨-1074986395664908294576108147728083492,-122763787823570965415631519524663513⟩ := by decide +kernel
theorem chunk005_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 72 12 = some ⟨-185963269618104101629551320320678237,-18454624592575971931307554918259475⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk005_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 60 12 12 chunk005_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 48 12 24 chunk005_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 36 12 36 chunk005_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 24 12 48 chunk005_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 12 12 60 chunk005_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 0 12 72 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
