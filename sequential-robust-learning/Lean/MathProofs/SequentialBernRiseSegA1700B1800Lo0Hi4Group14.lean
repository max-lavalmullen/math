import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 0 12 = some ⟨-20488550156207282757698771563834987007,49489617898327905446841683437024281428⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 12 12 = some ⟨-39168334051791859500531070328485268434,107405489519661923204431647463141691384⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 24 12 = some ⟨-46779589951249459252552506288578488580,19377335764730841014659396639574991600⟩ := by decide +kernel
theorem chunk028_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 36 12 = some ⟨-30411907344277918278196718790421578160,-8301348953364271424228578745462067345⟩ := by decide +kernel
theorem chunk028_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 48 12 = some ⟨-6754138923503850955961486755716618376,-1929221011438035277618890829314444359⟩ := by decide +kernel
theorem chunk028_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 60 12 = some ⟨-700947899023027049994010046544185026,-175781902658754349289523696701475536⟩ := by decide +kernel
theorem chunk028_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 72 12 = some ⟨-42675780864015104504222900452467547,-9151679995907530551403484797178137⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk028_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 60 12 12 chunk028_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 48 12 24 chunk028_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 36 12 36 chunk028_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 24 12 48 chunk028_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 12 12 60 chunk028_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 0 12 72 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 0 12 = some ⟨-13526595359015255303653256901510463136,64654354008176076648032658315415854965⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 12 12 = some ⟨-14747100168057238854116521150478142909,146753862833704700783916231681294356660⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 24 12 = some ⟨-33876188848946534785761678616819909880,37284050634070663230643130107435302491⟩ := by decide +kernel
theorem chunk029_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 36 12 = some ⟨-28885273572126439102675526246599979596,-7173936827709819133984233313750009029⟩ := by decide +kernel
theorem chunk029_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 48 12 = some ⟨-6697049010765538623741166100652288231,-1872138848849340846399664172837019599⟩ := by decide +kernel
theorem chunk029_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 60 12 = some ⟨-682255899498140164274333101909518032,-168026095310574872392090151193831457⟩ := by decide +kernel
theorem chunk029_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 72 12 = some ⟨-40096642372424842513686197772231080,-8445413943302855634022444917276303⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk029_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 60 12 12 chunk029_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 48 12 24 chunk029_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 36 12 36 chunk029_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 24 12 48 chunk029_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 12 12 60 chunk029_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 0 12 72 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
