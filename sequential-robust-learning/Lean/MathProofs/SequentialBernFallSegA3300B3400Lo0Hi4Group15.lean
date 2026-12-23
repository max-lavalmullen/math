import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 0 12 = some ⟨-45240867445206699815210337134002999692,-9835691485757160098700018970372466503⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 12 12 = some ⟨-84940884353495920000651211366883932724,-34753807475684114148455747571598863369⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 24 12 = some ⟨-29262495258711332447983707471270220401,-11315951233709174744891268631643235401⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 36 12 = some ⟨-133459696275186375976307637233476774,3387769347976330529149636988010974556⟩ := by decide +kernel
theorem chunk030_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 48 12 = some ⟨780470873034808817185011496882622749,2122148779588659943677764731873485561⟩ := by decide +kernel
theorem chunk030_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 60 12 = some ⟨116811920438133388748683717113660038,345884611074024876950147578421932724⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk030_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 48 12 12 chunk030_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 36 12 24 chunk030_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 24 12 36 chunk030_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 12 12 48 chunk030_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 30 0 12 60 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 0 12 = some ⟨-47979135103558726942237263602635042128,-11519133726261094252151484558846549038⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 12 12 = some ⟨-91570338797647251445061183631040486454,-39011031644720622234042914802785488232⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 24 12 = some ⟨-33526627423418719054399608836062933434,-13735535609013096518283118796622869027⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 36 12 = some ⟨-1029468831994974254715790067589057752,2392589322494598081802775293783372513⟩ := by decide +kernel
theorem chunk031_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 48 12 = some ⟨687163996207143389669945007343790448,1926659041005855582470286745516080362⟩ := by decide +kernel
theorem chunk031_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 60 12 = some ⟨106902689009095025701950283280744140,320467102782828086638342041647809687⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk031_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 48 12 12 chunk031_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 36 12 24 chunk031_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 24 12 36 chunk031_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 12 12 48 chunk031_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 31 0 12 60 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
