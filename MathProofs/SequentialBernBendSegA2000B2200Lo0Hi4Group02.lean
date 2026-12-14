import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 0 12 = some ⟨363018122397318441916929757588416525,1325301740374331616961253473536134867⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 12 12 = some ⟨1772654139813070845078266218497145081,6182434898098353626923449398996587680⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 24 12 = some ⟨2023967036543465903311756013738270517,8306170735438432646220558110056283530⟩ := by decide +kernel
theorem chunk004_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 36 12 = some ⟨1099588494827278362902233038881577001,5703370964603515081179917670413281584⟩ := by decide +kernel
theorem chunk004_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 48 12 = some ⟨345108880289801508091830559024616437,2417154209239918061666084323071983681⟩ := by decide +kernel
theorem chunk004_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 60 12 = some ⟨66999684304363253639085266780144208,660001168207215961628521140433713187⟩ := by decide +kernel
theorem chunk004_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 72 12 = some ⟨8493224065642777707363784341038082,120649814168352683652903837443277069⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk004_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 60 12 12 chunk004_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 48 12 24 chunk004_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 36 12 36 chunk004_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 24 12 48 chunk004_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 12 12 60 chunk004_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 0 12 72 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 0 12 = some ⟨581748020753594759739601072232319211,2180575002626457415293378810855260738⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 12 12 = some ⟨2788891801333773930892030257828986468,9797547642633144459324108550537004803⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 24 12 = some ⟨2884678394482466199624152720634213656,12499143000627590436758501254288403252⟩ := by decide +kernel
theorem chunk005_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 36 12 = some ⟨1377846445528024851544001306915159578,8007346369446971231357547650173470677⟩ := by decide +kernel
theorem chunk005_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 48 12 = some ⟨392952650054669261913325266321627291,3178744368496189945705295691599853213⟩ := by decide +kernel
theorem chunk005_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 60 12 = some ⟨69712712677999762525088387202163530,813513007579751035222340939218267432⟩ := by decide +kernel
theorem chunk005_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 72 12 = some ⟨8240507384810441938112124511139067,140415206230790103087433314497479684⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk005_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 60 12 12 chunk005_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 48 12 24 chunk005_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 36 12 36 chunk005_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 24 12 48 chunk005_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 12 12 60 chunk005_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 0 12 72 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
