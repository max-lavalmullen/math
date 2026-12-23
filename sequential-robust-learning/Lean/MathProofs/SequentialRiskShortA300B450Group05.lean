import MathProofs.SequentialRiskShortA300B450Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA300B450
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 0 8 = some ⟨0,39238647545080344140367474698825438141⟩ := by decide +kernel
theorem chunk010_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 8 8 = some ⟨17302005434967364046125441115302805,18528694668867675725453664649399312553⟩ := by decide +kernel
theorem chunk010_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 16 8 = some ⟨822137135147136821391817545306364,91685540854472330991729972006479999⟩ := by decide +kernel
theorem chunk010_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 24 8 = some ⟨36166542135135821760840325549,14705666784791756002714485713393⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk010_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 16 8 8 chunk010_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 8 8 16 chunk010_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 0 8 24 chunk010_00 h01
  exact h00
theorem chunk011_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 0 8 = some ⟨0,46552968338731698140850275730026079920⟩ := by decide +kernel
theorem chunk011_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 8 8 = some ⟨7765964995694916808071461783805378,17326917918722815110571527787693542142⟩ := by decide +kernel
theorem chunk011_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 16 8 = some ⟨549215326050036988261046057808261,79694979256676259024942413398188000⟩ := by decide +kernel
theorem chunk011_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 24 8 = some ⟨20345360582961789464952003373,11065177674047926165649917160014⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk011_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 16 8 8 chunk011_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 8 8 16 chunk011_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 0 8 24 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA300B450
