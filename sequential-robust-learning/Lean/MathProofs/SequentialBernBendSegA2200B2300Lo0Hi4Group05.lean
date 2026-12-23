import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 0 12 = some ⟨-3031643983208208885142414680648785815,7036943617295585940123320338057508405⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 12 12 = some ⟨-11909898082772637486300080744141498406,19540779176340352320335860951129321983⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 24 12 = some ⟨-15352040928809488116510290390643587912,14265795312782757160239945518059797025⟩ := by decide +kernel
theorem chunk010_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 36 12 = some ⟨-6049309927543692738790409385607538598,5882072687955867972743988693008458074⟩ := by decide +kernel
theorem chunk010_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 48 12 = some ⟨-513848935706135472932373836835603474,2586705871489177281972564408158520910⟩ := by decide +kernel
theorem chunk010_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 60 12 = some ⟨67234092195702316963403769912886341,829926337414343045738302245397572909⟩ := by decide +kernel
theorem chunk010_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 72 12 = some ⟨24088437897660465508934776395274672,167811875739244699588932771151043573⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk010_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 60 12 12 chunk010_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 48 12 24 chunk010_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 36 12 36 chunk010_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 24 12 48 chunk010_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 12 12 60 chunk010_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 0 12 72 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 0 12 = some ⟨-6352305850026960010111562749681659506,7449707099919024671191426106608648683⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 12 12 = some ⟨-23529281662409125063554266807162122889,17159457727855063214884040261173749484⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 24 12 = some ⟨-25055518086527229269390272585685242351,10191696522450934319457971711999739513⟩ := by decide +kernel
theorem chunk011_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 36 12 = some ⟨-8765857678933963812161296719178333132,4187668970379592990631148179465870934⟩ := by decide +kernel
theorem chunk011_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 48 12 = some ⟨-700065642723487524026003787052366089,2442536241797532390586808570687702585⟩ := by decide +kernel
theorem chunk011_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 60 12 = some ⟨85036746563639276085138025695098104,873130428434415657166464630636715438⟩ := by decide +kernel
theorem chunk011_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 72 12 = some ⟨28207128557567086810446751754169793,178237099795487783731198596934062587⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk011_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 60 12 12 chunk011_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 48 12 24 chunk011_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 36 12 36 chunk011_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 24 12 48 chunk011_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 12 12 60 chunk011_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 0 12 72 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
