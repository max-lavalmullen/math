import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 0 12 = some ⟨-173474554983570890069450186897227987,146370535032348078517389247981472422⟩ := by decide +kernel
theorem chunk000_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 12 12 = some ⟨-426423406613277808711991874854797297,379048755420339561532371796061954094⟩ := by decide +kernel
theorem chunk000_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 24 12 = some ⟨-189776184338460828361054183439328582,171143947881504293968921044030608099⟩ := by decide +kernel
theorem chunk000_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 36 12 = some ⟨-24733407652258449889200712396434244,22366040487063151818683976380473326⟩ := by decide +kernel
theorem chunk000_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 48 12 = some ⟨-1078257034925096600151845954950872,966279011103205972015630921487899⟩ := by decide +kernel
theorem chunk000_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 60 12 = some ⟨-16093921153963083609890751532556,14500778315011968145356850723716⟩ := by decide +kernel
theorem chunk000_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 72 12 = some ⟨-85350271099968857273927784362,77568543791664598731849946929⟩ := by decide +kernel
theorem chunk000_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 84 12 = some ⟨-163091051529503566801834841,148106381801638613157041726⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk000_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 72 12 12 chunk000_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 60 12 24 chunk000_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 48 12 36 chunk000_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 36 12 48 chunk000_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 24 12 60 chunk000_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 12 12 72 chunk000_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 0 0 12 84 chunk000_00 h01
  exact h00
theorem chunk001_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 0 12 = some ⟨-874701735219740467947629178550350197,773040640475731597980980209839433679⟩ := by decide +kernel
theorem chunk001_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 12 12 = some ⟨-1988528246998835754727566637276607867,1738901292749573755841038700642533940⟩ := by decide +kernel
theorem chunk001_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 24 12 = some ⟨-861739294292052236715296381477123703,747740938261758160075317788516163336⟩ := by decide +kernel
theorem chunk001_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 36 12 = some ⟨-106866591288945423769184703788412621,90016042235825930063465865813975239⟩ := by decide +kernel
theorem chunk001_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 48 12 = some ⟨-4444976038378010968238900818363823,3713939845828131521453745728339281⟩ := by decide +kernel
theorem chunk001_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 60 12 = some ⟨-62911016368921502406748116476535,51825507878712786894145208665319⟩ := by decide +kernel
theorem chunk001_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 72 12 = some ⟨-307845329678859954942859892825,254283111633002487330197033603⟩ := by decide +kernel
theorem chunk001_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 84 12 = some ⟨-545385298159057192402690521,447835184652338587899746515⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk001_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 72 12 12 chunk001_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 60 12 24 chunk001_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 48 12 36 chunk001_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 36 12 48 chunk001_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 24 12 60 chunk001_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 12 12 72 chunk001_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 1 0 12 84 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
