import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 0 12 = some ⟨-183192809718299782687360508383663511650,-5045762531612502811925633969376134182⟩ := by decide +kernel
theorem chunk014_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 12 12 = some ⟨-210876216517495822927358710572557276461,-32108255283495792463799875096693907742⟩ := by decide +kernel
theorem chunk014_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 24 12 = some ⟨-22013506593908924829923503336609836644,-1823264959160350242820922899829978109⟩ := by decide +kernel
theorem chunk014_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 36 12 = some ⟨-371328509678824532918375135664889094,-13405976388857008493037949796033963⟩ := by decide +kernel
theorem chunk014_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 48 12 = some ⟨-1651957834529347804059099471543846,-22452556315977297266358496538205⟩ := by decide +kernel
theorem chunk014_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 60 12 = some ⟨-2419802222625125407629916643325,-8622475076059822926791797476⟩ := by decide +kernel
theorem chunk014_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 72 12 = some ⟨-1252103963575108268771451634,8957739157732382719259501⟩ := by decide +kernel
theorem chunk014_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 84 12 = some ⟨-233680243271258615955952,12580189380744918846280⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk014_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 72 12 12 chunk014_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 60 12 24 chunk014_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 48 12 36 chunk014_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 36 12 48 chunk014_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 24 12 60 chunk014_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 12 12 72 chunk014_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 14 0 12 84 chunk014_00 h01
  exact h00
theorem chunk015_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 0 12 = some ⟨-217240307854992722291094789030400164858,-3575847873063388806638056549227276973⟩ := by decide +kernel
theorem chunk015_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 12 12 = some ⟨-237207900438892979639643280547731235389,-38522464639426286135657268063388249816⟩ := by decide +kernel
theorem chunk015_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 24 12 = some ⟨-22631203684468113750873677358029403892,-2079555466390074223482162173128492175⟩ := by decide +kernel
theorem chunk015_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 36 12 = some ⟨-326754609900682707999226334559175522,-13533468841633562674432843921135646⟩ := by decide +kernel
theorem chunk015_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 48 12 = some ⟨-1237105353475249972979589216189794,-21017117851368182625804127692646⟩ := by decide +kernel
theorem chunk015_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 60 12 = some ⟨-1546348736682369685306749671151,-8668208118376300220547216386⟩ := by decide +kernel
theorem chunk015_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 72 12 = some ⟨-680348680538790132331476546,-660208067991891117199658⟩ := by decide +kernel
theorem chunk015_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 84 12 = some ⟨-108771136793109172341480,2588483233703464601072⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk015_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 72 12 12 chunk015_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 60 12 24 chunk015_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 48 12 36 chunk015_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 36 12 48 chunk015_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 24 12 60 chunk015_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 12 12 72 chunk015_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 15 0 12 84 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
