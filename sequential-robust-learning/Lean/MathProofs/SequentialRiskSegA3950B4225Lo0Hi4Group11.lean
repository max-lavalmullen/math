import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 0 12 = some ⟨11983129760160484359819359738805496530,40075075907238473288604061634759661635⟩ := by decide +kernel
theorem chunk022_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 12 12 = some ⟨36436547461594747493502232041444463968,82177839190586694355643558517189102055⟩ := by decide +kernel
theorem chunk022_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 24 12 = some ⟨21721716572899605907370985789168985418,44371682647189873395002338035544668868⟩ := by decide +kernel
theorem chunk022_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 36 12 = some ⟨4423419516672796085716095693985957862,9163720904239251507797965528461167973⟩ := by decide +kernel
theorem chunk022_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 48 12 = some ⟨319198295523571485903646616749740892,976087718498060840566240528307157986⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk022_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 36 12 12 chunk022_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 24 12 24 chunk022_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 12 12 36 chunk022_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 22 0 12 48 chunk022_00 h01
  exact h00
theorem chunk023_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 0 12 = some ⟨10188710755674476022971708200322793976,35034136800143188715566390952033715405⟩ := by decide +kernel
theorem chunk023_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 12 12 = some ⟨31667375607645900719672668292636573540,74984235457837760377456808894927289528⟩ := by decide +kernel
theorem chunk023_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 24 12 = some ⟨19323091787157761019947331371692930620,41818578553346067659342744216664393104⟩ := by decide +kernel
theorem chunk023_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 36 12 = some ⟨4007081569749262666190241389915500809,8462593873545355034742987264250516308⟩ := by decide +kernel
theorem chunk023_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 48 12 = some ⟨291120517263560402440458122976146223,874883872129873771429999681161991107⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk023_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 36 12 12 chunk023_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 24 12 24 chunk023_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 12 12 36 chunk023_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 23 0 12 48 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
