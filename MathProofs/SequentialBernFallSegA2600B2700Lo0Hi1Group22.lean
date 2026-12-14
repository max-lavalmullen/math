import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 44 0 12 = some ⟨-805354606466155596132280602406492129,2830422439483552053742531443097554893⟩ := by decide +kernel
theorem chunk044_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 44 12 12 = some ⟨-1120564706918042931029518120210350732,12793426262817827411985245292160852798⟩ := by decide +kernel
theorem chunk044_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 44 24 12 = some ⟨-3386513925080895212947449003642140306,20222890721934261948744992772753651791⟩ := by decide +kernel
theorem chunk044_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 44 36 12 = some ⟨-4028056492366286974587082693653396104,21844870254136932729780379784303857904⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk044_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 44 24 12 12 chunk044_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 44 12 12 24 chunk044_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 44 0 12 36 chunk044_00 h01
  exact h00
theorem chunk045_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 45 0 12 = some ⟨-1312899765125910384862361004226445596,2650068124210467106110534249529024113⟩ := by decide +kernel
theorem chunk045_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 45 12 12 = some ⟨-3789786941106527858847173306461121927,11291032144443190248341748891070008082⟩ := by decide +kernel
theorem chunk045_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 45 24 12 = some ⟨-8464170256290663316416895007774089733,16853866185006055440179218689348314995⟩ := by decide +kernel
theorem chunk045_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 45 36 12 = some ⟨-9806299281355059014467475884025164084,17482208580112407643448232399262873876⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk045_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 45 24 12 12 chunk045_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 45 12 12 24 chunk045_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 45 0 12 36 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
