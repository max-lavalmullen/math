import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 6 0 12 = some ⟨272698038058951938880172109054628580,793606863907182807616599106266326885⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 6 12 12 = some ⟨1504821926333995966509700777683346533,3848367946274003446912615493434099606⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 6 24 12 = some ⟨2080708353062731717941799410791602249,5801798008566073270862274904561007954⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 6 36 12 = some ⟨1493098342693139023343587513861873701,4746308497161826859243365960277513290⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk006_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 6 24 12 12 chunk006_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 6 12 12 24 chunk006_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 6 0 12 36 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 7 0 12 = some ⟨370041675005598752723072115675791930,1124115128280601004510898351979908060⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 7 12 12 = some ⟨2030855657537373190750440296263164918,5305684414758787211183410880204812264⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 7 24 12 = some ⟨2646896723623501498942203711727623993,7678699964499802314463164189693131514⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 7 36 12 = some ⟨1762003751061187697465305440734881060,5972297312297294412337795237598234245⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk007_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 7 24 12 12 chunk007_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 7 12 12 24 chunk007_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 7 0 12 36 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
