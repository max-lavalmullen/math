import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 0 12 = some ⟨-37177612374466132943283765411383794938,2477709621039781975557690065421002480⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 12 12 = some ⟨-106155907807078964151963408174972510183,-9375291905262014865531770992933300070⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 24 12 = some ⟨-85767484235270961066257808705940965031,-23839050196046321020499414029240770448⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 36 12 = some ⟨-34903947248535414424832784059966298628,-11059887468295314792078500403722525796⟩ := by decide +kernel
theorem chunk024_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 48 12 = some ⟨-7140844765275402327873759198035475085,-2094702017239238126429515822380634522⟩ := by decide +kernel
theorem chunk024_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 60 12 = some ⟨-809761389388668533134175218154717473,-206862749528109451557464024881382585⟩ := by decide +kernel
theorem chunk024_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 72 12 = some ⟨-56960603856816024161774874458742512,-12504728103532831702025856367278688⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk024_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 60 12 12 chunk024_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 48 12 24 chunk024_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 36 12 36 chunk024_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 24 12 48 chunk024_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 12 12 60 chunk024_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 0 12 72 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 0 12 = some ⟨-33988324686842811068858941502425614841,11820149217137566295242884892778082133⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 12 12 = some ⟨-92279305280233431147338603614966502232,12294486717460299681988400825925239005⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 24 12 = some ⟨-78481625245040428064729437046584587633,-16847608276432844184977728372035772262⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 36 12 = some ⟨-33922635018868276455580539889439662674,-10549927171598884772560803012181773065⟩ := by decide +kernel
theorem chunk025_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 48 12 = some ⟨-7013285696648443124969514217062421495,-2050807614585019346784119104372321066⟩ := by decide +kernel
theorem chunk025_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 60 12 = some ⟨-776326649255855291063245140681688574,-197873786128166958149988725171845196⟩ := by decide +kernel
theorem chunk025_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 72 12 = some ⟨-52522384842598267292078160462599987,-11494846643366274950041910422835210⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk025_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 60 12 12 chunk025_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 48 12 24 chunk025_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 36 12 36 chunk025_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 24 12 48 chunk025_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 12 12 60 chunk025_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 0 12 72 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
