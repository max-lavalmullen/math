import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 0 12 = some ⟨25444565128576027948562290258781618518,100900026123263513958755399650410699775⟩ := by decide +kernel
theorem chunk012_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 12 12 = some ⟨23875359090696483236800227437730710391,51535040347556944079221201827859162187⟩ := by decide +kernel
theorem chunk012_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 24 12 = some ⟨725844531432295738072287236511767654,3816469881289220967227179163332624574⟩ := by decide +kernel
theorem chunk012_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 36 12 = some ⟨1812364478179048644401961175963078,29470843235347898654732898740542619⟩ := by decide +kernel
theorem chunk012_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 48 12 = some ⟨456573754273148081773411692712,22965351991938625663217296470775⟩ := by decide +kernel
theorem chunk012_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 60 12 = some ⟨12585473467191496289755288,1943221326062331326622504081⟩ := by decide +kernel
theorem chunk012_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 72 12 = some ⟨37029440303852322177,17416576800652384555971⟩ := by decide +kernel
theorem chunk012_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 84 12 = some ⟨11446179970792,16780781022435219⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk012_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 72 12 12 chunk012_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 60 12 24 chunk012_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 48 12 36 chunk012_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 36 12 48 chunk012_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 24 12 60 chunk012_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 12 12 72 chunk012_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 12 0 12 84 chunk012_00 h01
  exact h00
theorem chunk013_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 0 12 = some ⟨22135175285823613718283308251976641401,94554215466665213200940532857661157460⟩ := by decide +kernel
theorem chunk013_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 12 12 = some ⟨21888664255562407513513325332795612608,49266689115010973409982544105197252838⟩ := by decide +kernel
theorem chunk013_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 24 12 = some ⟨717941176370574129708498100016221260,3622921134602768079046831892100141041⟩ := by decide +kernel
theorem chunk013_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 36 12 = some ⟨1782865584068141688972061814920844,28885645824875804151275487800428294⟩ := by decide +kernel
theorem chunk013_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 48 12 = some ⟨451452419538932649665879931067,23459019010532921116072402457488⟩ := by decide +kernel
theorem chunk013_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 60 12 = some ⟨12406135904692531597637120,2026470136244256654055733633⟩ := by decide +kernel
theorem chunk013_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 72 12 = some ⟨36898271633323261701,19280690876579954761364⟩ := by decide +kernel
theorem chunk013_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 84 12 = some ⟨11692832846513,19808460993541713⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk013_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 72 12 12 chunk013_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 60 12 24 chunk013_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 48 12 36 chunk013_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 36 12 48 chunk013_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 24 12 60 chunk013_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 12 12 72 chunk013_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 13 0 12 84 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
