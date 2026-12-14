import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 0 12 = some ⟨-65864290315676501228823581169874874363,-4937396453715970978809386138087457259⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 12 12 = some ⟨-181387192679982542415283162699653221956,-39417671085450782769968149830471922494⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 24 12 = some ⟨-105289222396241188855018085886731439705,-32325379464016656139955107226287062608⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 36 12 = some ⟨-24879332967235465479046687263633070000,-6017506942238530232180606900932427494⟩ := by decide +kernel
theorem chunk018_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 48 12 = some ⟨-1379428052264233353150661122961295092,1386079174485170639702345839618669974⟩ := by decide +kernel
theorem chunk018_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 60 12 = some ⟨160446867773960673979490213022845493,945181044895085187254265851523448414⟩ := by decide +kernel
theorem chunk018_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 72 12 = some ⟨34309921508077846611753100439077743,174135198841588579401886778560099733⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk018_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 60 12 12 chunk018_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 48 12 24 chunk018_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 36 12 36 chunk018_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 24 12 48 chunk018_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 12 12 60 chunk018_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 0 12 72 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 0 12 = some ⟨-77463843276249311840637659291867939933,-7814017220789904433186256230289931303⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 12 12 = some ⟨-207272204697343449224804844706030554015,-48785312233072730559252837949939162825⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 24 12 = some ⟨-115563696750494992213736352665893571723,-38665061083891399462851998030547748283⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 36 12 = some ⟨-26986707411160036358555252557632773433,-7374726275934089320314639871178908489⟩ := by decide +kernel
theorem chunk019_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 48 12 = some ⟨-1586710038398566207298727999635941654,1094857050651521868628513059251704555⟩ := by decide +kernel
theorem chunk019_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 60 12 = some ⟨152971922997689968003570937574553861,901643230324385165331001159157155836⟩ := by decide +kernel
theorem chunk019_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 72 12 = some ⟨32409747208648098380298190490632076,164843408343014221219800328778691663⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk019_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 60 12 12 chunk019_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 48 12 24 chunk019_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 36 12 36 chunk019_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 24 12 48 chunk019_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 12 12 60 chunk019_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 0 12 72 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
