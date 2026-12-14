import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 0 12 = some ⟨-70866396906877171752622197094009657700,-5163288894822316657898795386681510003⟩ := by decide +kernel
theorem chunk010_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 12 12 = some ⟨-166178655550812465065618586699116573025,-15802261938940812571309370020426112082⟩ := by decide +kernel
theorem chunk010_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 24 12 = some ⟨-70178680465469821768010917964365073408,-4049578560022774615439069613104383836⟩ := by decide +kernel
theorem chunk010_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 36 12 = some ⟨-8856558931913688433927390720310072942,-262915787376523556397405976991764521⟩ := by decide +kernel
theorem chunk010_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 48 12 = some ⟨-432524965444294394079672799001414080,-6394721877058299655199381953890959⟩ := by decide +kernel
theorem chunk010_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 60 12 = some ⟨-9487050010499273276043948741094927,-67654187629659666243764262242782⟩ := by decide +kernel
theorem chunk010_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 72 12 = some ⟨-100883516141887900084530249985644,-339177397090790927581705057228⟩ := by decide +kernel
theorem chunk010_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 84 12 = some ⟨-542408718099296042834006466530,-826638451581412211281826274⟩ := by decide +kernel
theorem chunk010_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 96 12 = some ⟨-1499437516436506765243105450,-944141055472665924505758⟩ := by decide +kernel
theorem chunk010_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 108 12 = some ⟨-2162476746130326927785268,-490318134523921877522⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk010_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 96 12 12 chunk010_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 84 12 24 chunk010_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 72 12 36 chunk010_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 60 12 48 chunk010_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 48 12 60 chunk010_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 36 12 72 chunk010_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 24 12 84 chunk010_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 12 12 96 chunk010_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 10 0 12 108 chunk010_00 h01
  exact h00
theorem chunk011_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 0 12 = some ⟨-89923144363544581583119037543820252227,-8419036542818399546626640572910363105⟩ := by decide +kernel
theorem chunk011_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 12 12 = some ⟨-198199891843296872358763063698474919820,-22247816705980502937013813989468486276⟩ := by decide +kernel
theorem chunk011_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 24 12 = some ⟨-76822340330939851995590278735925800026,-5201381433700569381248238381672323287⟩ := by decide +kernel
theorem chunk011_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 36 12 = some ⟨-8620660826475150745137243507662010210,-303797583787875018377906213036766419⟩ := by decide +kernel
theorem chunk011_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 48 12 = some ⟨-369120210477683126065150055586181610,-6732008217355914755001025864180797⟩ := by decide +kernel
theorem chunk011_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 60 12 = some ⟨-7081774430975369894453078517014968,-66654714526649565884735300017777⟩ := by decide +kernel
theorem chunk011_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 72 12 = some ⟨-66178357311395306377877458182402,-322175270050082621132337085787⟩ := by decide +kernel
theorem chunk011_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 84 12 = some ⟨-314464654542924953185346766923,-776544427405763518629067362⟩ := by decide +kernel
theorem chunk011_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 96 12 = some ⟨-769299098042504121070265045,-955665372716692950705862⟩ := by decide +kernel
theorem chunk011_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 108 12 = some ⟨-980886495953496793419670,-591951488280930271803⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk011_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 96 12 12 chunk011_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 84 12 24 chunk011_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 72 12 36 chunk011_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 60 12 48 chunk011_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 48 12 60 chunk011_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 36 12 72 chunk011_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 24 12 84 chunk011_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 12 12 96 chunk011_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 11 0 12 108 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
