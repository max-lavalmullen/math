import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 0 12 = some ⟨12077001724606521914981798223520352959,34731275270588541595155327510879332515⟩ := by decide +kernel
theorem chunk016_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 12 12 = some ⟨52868025739965660906054620054888503840,92939781746146641467770015914146046943⟩ := by decide +kernel
theorem chunk016_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 24 12 = some ⟨43438720917057467848313036842356094819,69706478660130063161625014973854079830⟩ := by decide +kernel
theorem chunk016_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 36 12 = some ⟨15097311971204080997418281047822523550,26732588361410917678621822721415103067⟩ := by decide +kernel
theorem chunk016_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 48 12 = some ⟨2868487859540198378059623526265718902,5947323134100782465156162258228893791⟩ := by decide +kernel
theorem chunk016_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 60 12 = some ⟨322200393688324620791842394710178701,804282001136859842882975737498737986⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk016_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 48 12 12 chunk016_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 36 12 24 chunk016_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 24 12 36 chunk016_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 12 12 48 chunk016_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 16 0 12 60 chunk016_00 h01
  exact h00
theorem chunk017_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 0 12 = some ⟨13351987381409283911910657362783977089,37885978293136345936832244207859422281⟩ := by decide +kernel
theorem chunk017_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 12 12 = some ⟨57620948418834733047468711888848842112,99008715387944014979668757580481128533⟩ := by decide +kernel
theorem chunk017_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 24 12 = some ⟨46567902249330532190322524484461965534,72554173527427434551449230764010554644⟩ := by decide +kernel
theorem chunk017_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 36 12 = some ⟨15869107938329263465628654564449989995,27733593168831119579134796786720847439⟩ := by decide +kernel
theorem chunk017_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 48 12 = some ⟨2968502890057538618361660327314505980,6150708942837851482608371967293447142⟩ := by decide +kernel
theorem chunk017_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 60 12 = some ⟨328504026583316378698463874740657617,826971411038684045952970687958033614⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk017_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 48 12 12 chunk017_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 36 12 24 chunk017_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 24 12 36 chunk017_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 12 12 48 chunk017_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 17 0 12 60 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
