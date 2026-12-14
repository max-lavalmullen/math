import MathProofs.SequentialRiskShortA775B925Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA775B925
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 0 8 = some ⟨35942538060236512974801399492536,62081735273068105360613682390081131039⟩ := by decide +kernel
theorem chunk010_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 8 8 = some ⟨0,16970642973713820286233577255069419529⟩ := by decide +kernel
theorem chunk010_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 16 8 = some ⟨0,72673715348512649304985819625017669⟩ := by decide +kernel
theorem chunk010_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 24 8 = some ⟨0,51378284954209257093830341856846⟩ := by decide +kernel
theorem chunk010_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 32 8 = some ⟨0,7575748614064834612131886868⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk010_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 24 8 8 chunk010_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 16 8 16 chunk010_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 8 8 24 chunk010_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 10 0 8 32 chunk010_00 h01
  exact h00
theorem chunk011_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 0 8 = some ⟨854613928057148027148268044397109085,88712971276328597384456317613151011622⟩ := by decide +kernel
theorem chunk011_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 8 8 = some ⟨11256327225531974130167962799482327,23348351328264949805042581688321521201⟩ := by decide +kernel
theorem chunk011_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 16 8 = some ⟨0,76826731069947955732509462397236613⟩ := by decide +kernel
theorem chunk011_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 24 8 = some ⟨0,26694328428296917091658249189178⟩ := by decide +kernel
theorem chunk011_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 32 8 = some ⟨0,3206694858929959923414110973⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk011_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 24 8 8 chunk011_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 16 8 16 chunk011_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 8 8 24 chunk011_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 11 0 8 32 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA775B925
