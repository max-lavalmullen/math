import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 0 12 = some ⟨1030596566602332265664342650536047916,4561525663827142120369744284817892612⟩ := by decide +kernel
theorem chunk006_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 12 12 = some ⟨4753124595845730727606509021553406175,18402964043769456918984705883102551048⟩ := by decide +kernel
theorem chunk006_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 24 12 = some ⟨2945671936070899734149004831103325264,20439641164818198409473966880071111997⟩ := by decide +kernel
theorem chunk006_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 36 12 = some ⟨32892383271907309198520902904505707,9884778388357435788225384887068547069⟩ := by decide +kernel
theorem chunk006_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 48 12 = some ⟨-537193087654024255138301726896626783,2440962198023666766196749050962917651⟩ := by decide +kernel
theorem chunk006_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 60 12 = some ⟨-134351269104098915753690714129615846,337636083603779057555231721014078297⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk006_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 48 12 12 chunk006_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 36 12 24 chunk006_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 24 12 36 chunk006_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 12 12 48 chunk006_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 6 0 12 60 chunk006_00 h01
  exact h00
theorem chunk007_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 0 12 = some ⟨1191695419293664714413050497103754448,6443581038545264427454392047297021524⟩ := by decide +kernel
theorem chunk007_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 12 12 = some ⟨5661613357188015341465868347344913192,24696025521942078350924885248429449135⟩ := by decide +kernel
theorem chunk007_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 24 12 = some ⟨2775503264467082204808922724648514756,25969588352606957730775838937941735969⟩ := by decide +kernel
theorem chunk007_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 36 12 = some ⟨-1309753845258146322902925922145760966,11618924430834622364072191750274592625⟩ := by decide +kernel
theorem chunk007_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 48 12 = some ⟨-949131570393149327459055722637338046,2656450165872356234742631679879565609⟩ := by decide +kernel
theorem chunk007_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 60 12 = some ⟨-174712751203975886078614048750661895,359969847750640270114419116126882023⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk007_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 48 12 12 chunk007_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 36 12 24 chunk007_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 24 12 36 chunk007_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 12 12 48 chunk007_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 7 0 12 60 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
