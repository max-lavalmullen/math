import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 0 12 = some ⟨-5437324631256294164790878256342190103,80746396857467233212787253217294570138⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 12 12 = some ⟨10444532851786040187457024557424549565,189064420586815490477078637686962306299⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 24 12 = some ⟨-19697063956309629965105686845256626410,58284434030047695550439120178994012236⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 36 12 = some ⟨-27064363438246105951243630075851217164,-5860795228017895433111189695101590949⟩ := by decide +kernel
theorem chunk030_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 48 12 = some ⟨-6645489709853900200762740388344593047,-1821874032545977303771217444609454673⟩ := by decide +kernel
theorem chunk030_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 60 12 = some ⟨-665525809766678478291481375553148173,-162268132442073984478445844557942733⟩ := by decide +kernel
theorem chunk030_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 72 12 = some ⟨-37734740125160910698708019379872851,-7871757658201468017245964967453733⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk030_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 60 12 12 chunk030_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 48 12 24 chunk030_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 36 12 36 chunk030_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 24 12 48 chunk030_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 12 12 60 chunk030_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 30 0 12 72 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 0 12 = some ⟨2210829925540992849552177401787257159,97041332013115976937740107618636956658⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 12 12 = some ⟨35230055403152057263118453177159339348,235167088868105596613834076471741176957⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 24 12 = some ⟨-4849909456498368265436046100668438615,82771431241830228092073197359689809228⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 36 12 = some ⟨-25034284018776302146978045104491169721,-3973098898138923991906210391100079285⟩ := by decide +kernel
theorem chunk031_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 48 12 = some ⟨-6627629806326866496124444918104503991,-1778950641135771861526022086195846971⟩ := by decide +kernel
theorem chunk031_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 60 12 = some ⟨-655338435388328196760833565035342583,-158176003031173056488301329056532085⟩ := by decide +kernel
theorem chunk031_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 72 12 = some ⟨-35900421900015576568855840595539691,-7400935086895426403107688979027992⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk031_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 60 12 12 chunk031_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 48 12 24 chunk031_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 36 12 36 chunk031_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 24 12 48 chunk031_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 12 12 60 chunk031_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 31 0 12 72 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
