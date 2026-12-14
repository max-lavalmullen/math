import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 0 12 = some ⟨-12597737607795500145602872409803728,1845226014336910989134419826133897171⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 12 12 = some ⟨803099925384245258304096889875553811,7429788651523684947544077215768590836⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 24 12 = some ⟨-181521949163161077693156649031974804,10015752465553039417249022585698482959⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 36 12 = some ⟨-1827928695132155909137919028728832579,7785462337375440595407412198237283051⟩ := by decide +kernel
theorem chunk018_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 48 12 = some ⟨-1461576116683299087092969288746939138,4463443310668703726639032228646130130⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk018_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 36 12 12 chunk018_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 24 12 24 chunk018_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 12 12 36 chunk018_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 18 0 12 48 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 0 12 = some ⟨-249511543391349409785949187041191382,1965160004534463803682051987199502072⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 12 12 = some ⟨-244500011991672333344265516252087360,7496578565156108226104946416804788111⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 24 12 = some ⟨-2455228037109980828221884299798571307,9430129522761217207442682226571192851⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 36 12 = some ⟨-4059129771427769442983986031377608136,6837970634458202621400304535839084980⟩ := by decide +kernel
theorem chunk019_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 48 12 = some ⟨-2689674367099653655388531881911888772,3786155118095497627289716455921558563⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk019_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 36 12 12 chunk019_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 24 12 24 chunk019_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 12 12 36 chunk019_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 19 0 12 48 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
