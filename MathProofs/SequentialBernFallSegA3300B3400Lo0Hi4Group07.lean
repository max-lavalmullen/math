import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 0 12 = some ⟨5361346549425507090902644144742755222,14319256589905084908065832868650510592⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 12 12 = some ⟨17152110208130813802054512779165693822,41934698884622993673209637196740322037⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 24 12 = some ⟨12921373679240956542102483153014182139,32129749224747972377250096721306168838⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 36 12 = some ⟨5348179194452343625673831428209253655,13001696709725760101854262289634611393⟩ := by decide +kernel
theorem chunk014_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 48 12 = some ⟨1265270245643628789357048734654302778,3212490805185685751335405989050587353⟩ := by decide +kernel
theorem chunk014_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 60 12 = some ⟨170856072966752534427123494299900890,483567304405790338937548882569713667⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk014_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 48 12 12 chunk014_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 36 12 24 chunk014_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 24 12 36 chunk014_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 12 12 48 chunk014_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 14 0 12 60 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 0 12 = some ⟨5284928249424847752262514960003113684,14693043104375596689030205920801686496⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 12 12 = some ⟨16367662202341984883019450374284153606,41573754027005163549315695589978304931⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 24 12 = some ⟨12669529958517080319200612823870981352,31399491636035210326779102006126080956⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 36 12 = some ⟨5515252371397917419739761460106857257,13065074110586255680807252638861809657⟩ := by decide +kernel
theorem chunk015_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 48 12 = some ⟨1329268190451494215397909620317163189,3306825949213395176528341274678650489⟩ := by decide +kernel
theorem chunk015_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 60 12 = some ⟨178852672411757865779018226624124598,501121544885066142922312242466836671⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk015_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 48 12 12 chunk015_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 36 12 24 chunk015_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 24 12 36 chunk015_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 12 12 48 chunk015_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 15 0 12 60 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
