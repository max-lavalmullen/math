import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 0 12 = some ⟨-580250835799763891586694114545450285,2061868986539477025568917049424079986⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 12 12 = some ⟨-1832266163361460494325052755566403935,7363752292608663709570490427321184793⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 24 12 = some ⟨-5321630411014116959262032279959653542,8499212818070733190537171097067902880⟩ := by decide +kernel
theorem chunk020_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 36 12 = some ⟨-6633761198545025106844592786240527638,5570889557182263469094799896581390620⟩ := by decide +kernel
theorem chunk020_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 48 12 = some ⟨-4019007471457395142750164904347896849,3006019281283760543882185659887705225⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk020_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 36 12 12 chunk020_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 24 12 24 chunk020_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 12 12 36 chunk020_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 0 12 48 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 0 12 = some ⟨-998722248846414350263933690448928271,2126477810131304076765155330759794116⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 12 12 = some ⟨-3804711986595164529280859326021064865,6969835186417332886638778889122875759⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 24 12 = some ⟨-8660903198405527038944807418968518363,7130980533011140237526824509516391457⟩ := by decide +kernel
theorem chunk021_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 36 12 = some ⟨-9519642669193863720482076781472921270,4055664653881997018448842548101129084⟩ := by decide +kernel
theorem chunk021_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 48 12 = some ⟨-5421753443705783592996752031639263997,2128533274689948086947459711974139127⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk021_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 36 12 12 chunk021_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 24 12 24 chunk021_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 12 12 36 chunk021_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 0 12 48 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
