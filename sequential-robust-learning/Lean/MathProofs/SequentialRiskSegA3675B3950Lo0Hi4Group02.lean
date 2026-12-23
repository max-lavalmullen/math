import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 0 12 = some ⟨269512096197744055148141705113996370,1841227033367088413237111847746797286⟩ := by decide +kernel
theorem chunk004_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 12 12 = some ⟨1396882680413125330362214089005029368,7182069258962110963246392833541603277⟩ := by decide +kernel
theorem chunk004_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 24 12 = some ⟨1578702941601873427441387671203696665,7640098534151034864237765699250021978⟩ := by decide +kernel
theorem chunk004_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 36 12 = some ⟨798109082577357724373741072053798257,3772492336877116321073951659721805290⟩ := by decide +kernel
theorem chunk004_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 48 12 = some ⟨215787516391677029783565505891272297,1014597408083423705141382977108892254⟩ := by decide +kernel
theorem chunk004_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 60 12 = some ⟨33612855104293350009228768893820277,159807155341194657960516557172738375⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk004_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 48 12 12 chunk004_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 36 12 24 chunk004_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 24 12 36 chunk004_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 12 12 48 chunk004_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 4 0 12 60 chunk004_00 h01
  exact h00
theorem chunk005_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 0 12 = some ⟨543075524364924532199716179036844635,2991082300553306272194199732017552726⟩ := by decide +kernel
theorem chunk005_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 12 12 = some ⟨2791736077500317381270481411656279996,11496661687497116567458418670200918925⟩ := by decide +kernel
theorem chunk005_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 24 12 = some ⟨3087769468956503179749470933154324710,11871633017158133354215842566373975242⟩ := by decide +kernel
theorem chunk005_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 36 12 = some ⟨1513753415452711815133880813233226438,5652814888954063172660336655784680576⟩ := by decide +kernel
theorem chunk005_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 48 12 = some ⟨395107614972928096098688508820794023,1472677363193028093965929585907634247⟩ := by decide +kernel
theorem chunk005_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 60 12 = some ⟨59386772354356612750278623854422985,224784251993615891817052322412094160⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk005_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 48 12 12 chunk005_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 36 12 24 chunk005_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 24 12 36 chunk005_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 12 12 48 chunk005_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 5 0 12 60 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
