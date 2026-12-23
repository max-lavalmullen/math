import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 0 12 = some ⟨-134828791929351417661239204486984368922,-9209265324235882265238668594893606969⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 12 12 = some ⟨-341481543732531323313666178517358782494,-56847814722943342217572566415357712375⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 24 12 = some ⟨-174921657592424646381134616957693925490,-49183696373635306867873196173277610252⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 36 12 = some ⟨-39457838744990974456445833003174731134,-9322169345075317911157241067704525634⟩ := by decide +kernel
theorem chunk022_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 48 12 = some ⟨-2922582490899018803998552157340591753,972781687097934272519192100030175341⟩ := by decide +kernel
theorem chunk022_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 60 12 = some ⟨81863167358536815335547054646565618,847504769396673022571902624848983840⟩ := by decide +kernel
theorem chunk022_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 72 12 = some ⟨19568587692122678638550054484853138,136313703423952849697796896145474712⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk022_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 60 12 12 chunk022_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 48 12 24 chunk022_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 36 12 36 chunk022_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 24 12 48 chunk022_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 12 12 60 chunk022_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 0 12 72 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 0 12 = some ⟨-149331867499488684096292939151092932973,-10230585522392138361978490577308566785⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 12 12 = some ⟨-370872918793637508156579676945671881024,-61053434883904309482171211369703221087⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 24 12 = some ⟨-187494744324281018510930690996169064689,-54832167793513291312689258057486649278⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 36 12 = some ⟨-42066958007856834018802375312722756729,-11133350690823537021960193927441450739⟩ := by decide +kernel
theorem chunk023_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 48 12 = some ⟨-3300617238194866004609794779281139219,626065903078372138610743350767294890⟩ := by decide +kernel
theorem chunk023_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 60 12 = some ⟨70887153802863304660210164335983265,788867009025349868649574079536180794⟩ := by decide +kernel
theorem chunk023_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 72 12 = some ⟨17950719654068141016009778200533791,127472460092629152842718932093334059⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk023_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 60 12 12 chunk023_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 48 12 24 chunk023_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 36 12 36 chunk023_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 24 12 48 chunk023_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 12 12 60 chunk023_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 0 12 72 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
