import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 0 12 = some ⟨-18957386245699051090941477824670903408,-5461544696290690309561767817312605273⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 12 12 = some ⟨-70545216912990107295005904834371819603,-25254321567596624162673057634871827740⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 24 12 = some ⟨-71447647500706954624693719921999319258,-22946762450888566675220402695579881084⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 36 12 = some ⟨-33999552165506058749281468533325964281,-9423898672912365824660882294283292100⟩ := by decide +kernel
theorem chunk012_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 48 12 = some ⟨-9238434849452926795411225691955062000,-2237066036133446689268799054004228747⟩ := by decide +kernel
theorem chunk012_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 60 12 = some ⟨-1582935153905812296099462836162101702,-336671639464930436289985844164422848⟩ := by decide +kernel
theorem chunk012_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 72 12 = some ⟨-179615441830418161626827714527063760,-33864177580024094090323440601104338⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk012_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 60 12 12 chunk012_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 48 12 24 chunk012_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 36 12 36 chunk012_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 24 12 48 chunk012_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 12 12 60 chunk012_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 0 12 72 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 0 12 = some ⟨-22483104640302035182723943862439230782,-6898403023675207704507319359121797894⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 12 12 = some ⟨-81276159789793608097345075086917792956,-30484183823369390733062311838741680579⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 24 12 = some ⟨-78929217225862677242010188684447814256,-26277649593191830997175840387033930627⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 36 12 = some ⟨-35725728501778951180100921707826752656,-10289657211232829346180262657805902891⟩ := by decide +kernel
theorem chunk013_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 48 12 = some ⟨-9233816486165551167588551797360866317,-2328397490289050489620909663075335726⟩ := by decide +kernel
theorem chunk013_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 60 12 = some ⟨-1508993485602403518634366320966695318,-335261614628477200361147691518597594⟩ := by decide +kernel
theorem chunk013_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 72 12 = some ⟨-162582337506576612768415505521295662,-32115726897684615050994353332133049⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk013_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 60 12 12 chunk013_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 48 12 24 chunk013_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 36 12 36 chunk013_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 24 12 48 chunk013_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 12 12 60 chunk013_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 0 12 72 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
