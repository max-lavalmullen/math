import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 0 12 = some ⟨-79001858713973101865992025367036554479,89520502839895881766116380328296545661⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 12 12 = some ⟨-158495252521711681957229286183377386123,109920396411774114733386649630577182336⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 24 12 = some ⟨-155154022599806778249067193603830957824,-34223130310565885802021969784594842879⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 36 12 = some ⟨-60140694496620925873500670756121695061,-24613178524029707284352304894254819741⟩ := by decide +kernel
theorem chunk030_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 48 12 = some ⟨-8074116411030273392544147548535989173,-2655802445323656976368133160685585784⟩ := by decide +kernel
theorem chunk030_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 60 12 = some ⟨-284885537342049474182418042291634823,52506554797583025846394789001695996⟩ := by decide +kernel
theorem chunk030_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 72 12 = some ⟨7229372263414481879732642819067803,54363199456853428563510888940998771⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk030_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 60 12 12 chunk030_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 48 12 24 chunk030_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 36 12 36 chunk030_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 24 12 48 chunk030_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 12 12 60 chunk030_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 0 12 72 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 0 12 = some ⟨-65969296899721567193840620387365590795,115964883273378773451721014367276021097⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 12 12 = some ⟨-113061903802946869362775743343414540443,170896069848481437525850326133780682846⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 24 12 = some ⟨-143339145114181703540143477799379691927,-18625009036423182575199547775829624456⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 36 12 = some ⟨-64521623638760408127954542380571864424,-25248576332213531784652443493359822448⟩ := by decide +kernel
theorem chunk031_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 48 12 = some ⟨-8898971910156621540939143313922826565,-3062306758820322945564605200722339415⟩ := by decide +kernel
theorem chunk031_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 60 12 = some ⟨-370623139731996099794436113120717659,-804149095208398829371709857386371⟩ := by decide +kernel
theorem chunk031_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 72 12 = some ⟨5487524402788443152021500216692377,46326703652461056320719422989663599⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk031_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 60 12 12 chunk031_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 48 12 24 chunk031_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 36 12 36 chunk031_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 24 12 48 chunk031_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 12 12 60 chunk031_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 0 12 72 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
