import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 0 12 = some ⟨-41250115622025921478917930453834784017,-14899088916410553482749260492096622602⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 12 12 = some ⟨-130317141042300738831809276928634925161,-50161236328851221529783999635073197334⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 24 12 = some ⟨-101034838545531061571055931680594681780,-35940180463774224332977725617459383426⟩ := by decide +kernel
theorem chunk020_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 36 12 = some ⟨-37682950980568777835664542201112882210,-12233629764431091594647726005111672815⟩ := by decide +kernel
theorem chunk020_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 48 12 = some ⟨-7845099097291396167535839430951618294,-2284351254534313566491074605173048807⟩ := by decide +kernel
theorem chunk020_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 60 12 = some ⟨-988387147844031848432351160699247231,-252958625357506361127076749817637590⟩ := by decide +kernel
theorem chunk020_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 72 12 = some ⟨-80459989504428407012820951008342605,-17940489894812488810358840451454631⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk020_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 60 12 12 chunk020_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 48 12 24 chunk020_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 36 12 36 chunk020_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 24 12 48 chunk020_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 12 12 60 chunk020_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 0 12 72 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 0 12 = some ⟨-41277832838052308536209374619749451381,-12496777822096572052657718821565675773⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 12 12 = some ⟨-129524386145067748320262873259627026402,-46529304206659411075132553290306508507⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 24 12 = some ⟨-99305255314746671813545922836922774567,-34528789212482854133778081218050924623⟩ := by decide +kernel
theorem chunk021_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 36 12 = some ⟨-37253311926199996284554668372832797668,-12062824251479672895369108957037516669⟩ := by decide +kernel
theorem chunk021_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 48 12 = some ⟨-7664061723713723514066502850346469747,-2240034600024763593878342605585528629⟩ := by decide +kernel
theorem chunk021_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 60 12 = some ⟨-939435031766512690245579737439439670,-240712006161800271426266407585869950⟩ := by decide +kernel
theorem chunk021_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 72 12 = some ⟨-73678891342377187128375043653439282,-16361007423056330470726397046883252⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk021_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 60 12 12 chunk021_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 48 12 24 chunk021_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 36 12 36 chunk021_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 24 12 48 chunk021_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 12 12 60 chunk021_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 0 12 72 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
