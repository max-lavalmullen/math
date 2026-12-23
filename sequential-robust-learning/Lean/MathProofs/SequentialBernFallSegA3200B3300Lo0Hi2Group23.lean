import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk046_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 46 0 12 = some ⟨-28899594442420953258395418402247231846,-6771965492930298433954793329850456770⟩ := by decide +kernel
theorem chunk046_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 46 12 12 = some ⟨-83600331320987171667304446688505604949,-37326245992256965581909324960033827208⟩ := by decide +kernel
theorem chunk046_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 46 24 12 = some ⟨-63541212500790160704807571681762148480,-33135644563394954308976261489117725552⟩ := by decide +kernel
theorem chunk046_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 46 36 12 = some ⟨-18891590790735019791938382801963225949,-8166804974769171026136923985686852830⟩ := by decide +kernel

theorem row046 : row 46 = some (R 46) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk046_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 46 24 12 12 chunk046_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 46 12 12 24 chunk046_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 46 0 12 36 chunk046_00 h01
  exact h00
theorem chunk047_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 47 0 12 = some ⟨-30578223909663688250634131025682946364,-7597840419132357853573196095557626775⟩ := by decide +kernel
theorem chunk047_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 47 12 12 = some ⟨-88237782465153228170861272269307611739,-40513007438295402583955089205634901723⟩ := by decide +kernel
theorem chunk047_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 47 24 12 = some ⟨-68107288797077766283874765161127028004,-36187169364285556795909124886776851403⟩ := by decide +kernel
theorem chunk047_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 47 36 12 = some ⟨-21325345577585882625674206483300855747,-9744139193286143643637883658052553137⟩ := by decide +kernel

theorem row047 : row 47 = some (R 47) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk047_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 47 24 12 12 chunk047_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 47 12 12 24 chunk047_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 47 0 12 36 chunk047_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
