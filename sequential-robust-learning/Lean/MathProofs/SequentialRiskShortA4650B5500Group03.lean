import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 0 12 = some ⟨17456567237318929001570322301029707159,73848588634994161947387958089282996581⟩ := by decide +kernel
theorem chunk006_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 12 12 = some ⟨14058339948445447065253844104644558060,45369187061529675943811070921191585675⟩ := by decide +kernel
theorem chunk006_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 24 12 = some ⟨431608526247512275082070202944061465,2479021884860217105179935157487928286⟩ := by decide +kernel
theorem chunk006_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 36 12 = some ⟨1124596250894331094880913153634603,15136440308944038397916629217778056⟩ := by decide +kernel
theorem chunk006_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 48 12 = some ⟨294614405807024285126863036598,9720061561763217080752118552689⟩ := by decide +kernel
theorem chunk006_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 60 12 = some ⟨7938963677269123938252438,668530643288532277958092214⟩ := by decide +kernel
theorem chunk006_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 72 12 = some ⟨22897809136505165069,4668847296808323087224⟩ := by decide +kernel
theorem chunk006_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 84 12 = some ⟨6886976430941,3502913233255692⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk006_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 72 12 12 chunk006_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 60 12 24 chunk006_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 48 12 36 chunk006_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 36 12 48 chunk006_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 24 12 60 chunk006_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 12 12 72 chunk006_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 6 0 12 84 chunk006_00 h01
  exact h00
theorem chunk007_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 0 12 = some ⟨23473941973472191124391318623500120409,84979248087768753529788951629853424324⟩ := by decide +kernel
theorem chunk007_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 12 12 = some ⟨18049207927857365695476696437911084005,50040864964572991740264808774953826518⟩ := by decide +kernel
theorem chunk007_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 24 12 = some ⟨521426129700987488040848895482689608,2941239757849708462581504357831814777⟩ := by decide +kernel
theorem chunk007_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 36 12 = some ⟨1347103827240498013669897375801960,18679163604982609795801596884363613⟩ := by decide +kernel
theorem chunk007_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 48 12 = some ⟨350061510862227968246081127613,12584979741344055697958066230521⟩ := by decide +kernel
theorem chunk007_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 60 12 = some ⟨9436939607612973458835572,865170653595684919546161855⟩ := by decide +kernel
theorem chunk007_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 72 12 = some ⟨27114929172983516465,6373676153628353615341⟩ := by decide +kernel
theorem chunk007_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 84 12 = some ⟨8082296600106,4883319012659976⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk007_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 72 12 12 chunk007_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 60 12 24 chunk007_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 48 12 36 chunk007_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 36 12 48 chunk007_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 24 12 60 chunk007_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 12 12 72 chunk007_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 7 0 12 84 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
