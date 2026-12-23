import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk046_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 0 12 = some ⟨-36854763684874392417691420447409371733,-7499363130496419415965658705505695631⟩ := by decide +kernel
theorem chunk046_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 12 12 = some ⟨-139970747086810962079849230367096126455,-44792243356679759636065828447123618109⟩ := by decide +kernel
theorem chunk046_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 24 12 = some ⟨-150891548542241287443280728043607379296,-65053735559519747391457242982714431872⟩ := by decide +kernel
theorem chunk046_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 36 12 = some ⟨-91860041013697212924776983975310425793,-50682649149033277156148820600609514296⟩ := by decide +kernel
theorem chunk046_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 48 12 = some ⟨-38277543054828354773498042386666434614,-23151122882077774755695514343580761779⟩ := by decide +kernel

theorem row046 : row 46 = some (R 46) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk046_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 36 12 12 chunk046_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 24 12 24 chunk046_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 12 12 36 chunk046_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 0 12 48 chunk046_00 h01
  exact h00
theorem chunk047_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 0 12 = some ⟨-37695400439672117416064647844038346442,-7466781499002497437247035811952661305⟩ := by decide +kernel
theorem chunk047_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 12 12 = some ⟨-141895040258648633418289645639507777372,-44084174971817150179491587862197058908⟩ := by decide +kernel
theorem chunk047_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 24 12 = some ⟨-152224829194233604637151387867074276295,-64501893185556081551201879832118075533⟩ := by decide +kernel
theorem chunk047_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 36 12 = some ⟨-93456209170260799111461264998610003330,-51196746408803743636347804424043487859⟩ := by decide +kernel
theorem chunk047_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 48 12 = some ⟨-39348749183461726680954349584449875161,-24147749660283337356859511750130709762⟩ := by decide +kernel

theorem row047 : row 47 = some (R 47) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk047_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 36 12 12 chunk047_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 24 12 24 chunk047_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 12 12 36 chunk047_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 0 12 48 chunk047_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
