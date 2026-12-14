import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 0 12 = some ⟨56917294803454554969527912172367813,303867366393300525932348550147520660⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 12 12 = some ⟨290115487218332221468797171385378709,1472426565502053273240291469623489613⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 24 12 = some ⟨376268474332774786051656964870754529,2115793062370631869245949821981656401⟩ := by decide +kernel
theorem chunk002_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 36 12 = some ⟨242746198632212736324134742875211278,1590105896361469110153882982114281980⟩ := by decide +kernel
theorem chunk002_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 48 12 = some ⟨91770250480061217675029677108740226,744673069882219699525117768067737466⟩ := by decide +kernel
theorem chunk002_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 60 12 = some ⟨21958570995450793713304410252077547,227620804241826302036302928320160793⟩ := by decide +kernel
theorem chunk002_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 72 12 = some ⟨3492798009503602102047238934680374,46808487239156555447086991354751380⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk002_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 60 12 12 chunk002_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 48 12 24 chunk002_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 36 12 36 chunk002_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 24 12 48 chunk002_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 12 12 60 chunk002_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 0 12 72 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 0 12 = some ⟨170885315086466911483248739169975281,694721148340878852332071535265397126⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 12 12 = some ⟨856905165720883344523729073439520824,3293164500897497418158069724309717146⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 24 12 = some ⟨1046688174032193576591519374739219456,4553914620495102568776796593197438082⟩ := by decide +kernel
theorem chunk003_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 36 12 = some ⟨623260156960244412950586444968332455,3240938967716489184554522538672220440⟩ := by decide +kernel
theorem chunk003_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 48 12 = some ⟨214198670805059413642931069545205913,1434443383583736826745735338312295141⟩ := by decide +kernel
theorem chunk003_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 60 12 = some ⟨46104815390873799260229734094087710,410984871844794680564130126104139056⟩ := by decide +kernel
theorem chunk003_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 72 12 = some ⟨6471755018692689618992431448562394,78577019594782614699887825638117421⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk003_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 60 12 12 chunk003_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 48 12 24 chunk003_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 36 12 36 chunk003_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 24 12 48 chunk003_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 12 12 60 chunk003_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 0 12 72 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
