import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 0 12 = some ⟨-232060435036615735296689885706081123932,29594368029160968885530302319736455206⟩ := by decide +kernel
theorem chunk018_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 12 12 = some ⟨-377520817487788382040431022269445035628,-9379660103153786478786887110097214016⟩ := by decide +kernel
theorem chunk018_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 24 12 = some ⟨-107130420136549089569768025855556437531,-10089318951394738451631535695239132791⟩ := by decide +kernel
theorem chunk018_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 36 12 = some ⟨-6598517436679040156062673711994000748,-427236900429098788774477699901612862⟩ := by decide +kernel
theorem chunk018_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 48 12 = some ⟨-126376311246521067432451778741582330,-5140757931596846567444258838793296⟩ := by decide +kernel
theorem chunk018_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 60 12 = some ⟨-1052350244589392701606453906148934,-26882046192659390764455037690793⟩ := by decide +kernel
theorem chunk018_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 72 12 = some ⟨-4284064797307372631861631895905,-68855982798925386389305544680⟩ := by decide +kernel
theorem chunk018_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 84 12 = some ⟨-8970545925091525313577733510,-89994495814784761731514042⟩ := by decide +kernel
theorem chunk018_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 96 12 = some ⟨-9643099381291298384082598,-60882759603644491978485⟩ := by decide +kernel
theorem chunk018_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 108 12 = some ⟨-5446750501495080901535,-21307725314937720556⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk018_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 96 12 12 chunk018_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 84 12 24 chunk018_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 72 12 36 chunk018_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 60 12 48 chunk018_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 48 12 60 chunk018_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 36 12 72 chunk018_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 24 12 84 chunk018_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 12 12 96 chunk018_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 18 0 12 108 chunk018_00 h01
  exact h00
theorem chunk019_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 0 12 = some ⟨-237861638330093106711937655485753636261,71495511426989395354468757624464854902⟩ := by decide +kernel
theorem chunk019_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 12 12 = some ⟨-384207826203068945259643052964225282655,27031762632980572404556949600112083586⟩ := by decide +kernel
theorem chunk019_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 24 12 = some ⟨-110897591885980496032363067029376662468,-10196806183500201084725754440274149318⟩ := by decide +kernel
theorem chunk019_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 36 12 = some ⟨-6577980912145027223159062700331644679,-446035949069420236769325993234072067⟩ := by decide +kernel
theorem chunk019_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 48 12 = some ⟨-114309773484598022870401416303546176,-4941868867456237713486685965716498⟩ := by decide +kernel
theorem chunk019_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 60 12 = some ⟨-852224953027700088951283469895549,-23240067803593520735389853277871⟩ := by decide +kernel
theorem chunk019_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 72 12 = some ⟨-3103823954861153796225777689405,-53268551618233232402197492309⟩ := by decide +kernel
theorem chunk019_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 84 12 = some ⟨-5770463512374683923428766088,-61965279027707389153650405⟩ := by decide +kernel
theorem chunk019_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 96 12 = some ⟨-5554610426101763711502587,-37107081465969846379333⟩ := by decide +kernel
theorem chunk019_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 108 12 = some ⟨-2789150044686183190803,-11525639705069314944⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk019_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 96 12 12 chunk019_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 84 12 24 chunk019_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 72 12 36 chunk019_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 60 12 48 chunk019_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 48 12 60 chunk019_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 36 12 72 chunk019_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 24 12 84 chunk019_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 12 12 96 chunk019_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 19 0 12 108 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
