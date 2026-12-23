import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 0 12 = some ⟨-102623753998860746277595493676768094983,43452198316095540272110852119093768386⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 12 12 = some ⟨-233547380574246080935032984622429628455,12770855757807877719281102054977267881⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 24 12 = some ⟨-167230066307820125916294941248804373288,-51462836915008136849806392764184525264⟩ := by decide +kernel
theorem chunk028_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 36 12 = some ⟨-52038941695493167705712932351635163421,-22529794562988442651122371197953372316⟩ := by decide +kernel
theorem chunk028_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 48 12 = some ⟨-6505340200118709479445622215465773769,-1937193365630844736575255688452897787⟩ := by decide +kernel
theorem chunk028_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 60 12 = some ⟨-131681613516506008304064549098197509,192461539580983405351172857371391746⟩ := by decide +kernel
theorem chunk028_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 72 12 = some ⟨11211512388049613938970744103439918,72139599452768773229435053946064836⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk028_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 60 12 12 chunk028_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 48 12 24 chunk028_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 36 12 36 chunk028_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 24 12 48 chunk028_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 12 12 60 chunk028_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 0 12 72 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 0 12 = some ⟨-91582652069716765885737284296730898853,65680135108796021471077114028895183783⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 12 12 = some ⟨-199536392171420904303532630188201334939,56367179670169492939215932809363328056⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 24 12 = some ⟨-163106217172204339128729319574703616789,-44340634785652124486282015190909808293⟩ := by decide +kernel
theorem chunk029_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 36 12 = some ⟨-56046473532621431542969512085614365995,-23675896739131403283972907917351692742⟩ := by decide +kernel
theorem chunk029_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 48 12 = some ⟨-7283012582452853283715251859529501725,-2283258250404684986264897121189870326⟩ := by decide +kernel
theorem chunk029_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 60 12 = some ⟨-206089301273914653782823590546796762,115813408470005301685349972376585924⟩ := by decide +kernel
theorem chunk029_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 72 12 = some ⟨9114399174302285779013276390537435,63061650468771111093811631530382080⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk029_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 60 12 12 chunk029_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 48 12 24 chunk029_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 36 12 36 chunk029_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 24 12 48 chunk029_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 12 12 60 chunk029_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 0 12 72 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
