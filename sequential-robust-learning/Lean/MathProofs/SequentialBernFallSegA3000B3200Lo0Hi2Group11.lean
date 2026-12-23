import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 0 12 = some ⟨2820561043693434460832281492017001334,6373513764549147113265989452257074123⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 12 12 = some ⟨15037433868474070876499203495469928980,30067154571384501225920187473562270485⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 24 12 = some ⟨22150506143034197810927566756367786980,45070804111156195067420686563063822002⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 36 12 = some ⟨19336689341899682524183144880017110290,41646025713065605490111572439155967593⟩ := by decide +kernel
theorem chunk022_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 48 12 = some ⟨13060700723294645985795283796851704935,28305633553535468950497737278486573547⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk022_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 36 12 12 chunk022_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 24 12 24 chunk022_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 12 12 36 chunk022_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 0 12 48 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 0 12 = some ⟨2925526719759071392475701826549244587,6640474059607859238276196394481653620⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 12 12 = some ⟨15241999507308192966752069185413946675,30971218320050514749583130711766209378⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 24 12 = some ⟨22015334560712674968360785695527416259,45633409363388460116500166598201500432⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 36 12 = some ⟨19178007576297105886895183014933079006,41594682956148828799424007067388455878⟩ := by decide +kernel
theorem chunk023_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 48 12 = some ⟨13077985377114155646279306873437217397,28289173619729111442883639845151894353⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk023_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 36 12 12 chunk023_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 24 12 24 chunk023_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 12 12 36 chunk023_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 0 12 48 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
