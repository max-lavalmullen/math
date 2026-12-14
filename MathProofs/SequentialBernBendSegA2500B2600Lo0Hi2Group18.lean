import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 0 12 = some ⟨-20367394346288996979515828101141751418,-2925301232984157743553993378940021845⟩ := by decide +kernel
theorem chunk036_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 12 12 = some ⟨-84713885125736170246497530518946163567,-26458807144208067556977593514200385037⟩ := by decide +kernel
theorem chunk036_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 24 12 = some ⟨-103302407572088333771362045364297558428,-43516114591507726625764110550184400391⟩ := by decide +kernel
theorem chunk036_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 36 12 = some ⟨-65905553626251670776728046614496766394,-32583242059975457826288540837702151392⟩ := by decide +kernel
theorem chunk036_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 48 12 = some ⟨-27218628560910406466981677533541827162,-12573232945349650941773333692281464775⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk036_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 36 12 12 chunk036_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 24 12 24 chunk036_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 12 12 36 chunk036_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 0 12 48 chunk036_00 h01
  exact h00
theorem chunk037_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 0 12 = some ⟨-22297031533214726607335372995728141154,-3539641734483101790233679024629814046⟩ := by decide +kernel
theorem chunk037_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 12 12 = some ⟨-91760434494220001137788810933323090079,-29686541730423735233756933484547970404⟩ := by decide +kernel
theorem chunk037_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 24 12 = some ⟨-110209728536221816489817372934872594099,-47406330594254905335291125076174935503⟩ := by decide +kernel
theorem chunk037_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 36 12 = some ⟨-69124170230836524940499678013165868083,-35185831410921168402477714623179387952⟩ := by decide +kernel
theorem chunk037_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 48 12 = some ⟨-28394377342784999193199935705618030801,-13634399139047367164362422334715035219⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk037_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 36 12 12 chunk037_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 24 12 24 chunk037_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 12 12 36 chunk037_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 0 12 48 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
