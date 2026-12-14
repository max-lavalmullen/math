import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk062_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 0 12 = some ⟨-22182612230284517387157515938788841986,31039255434376629034393173227899819019⟩ := by decide +kernel
theorem chunk062_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 12 12 = some ⟨-49127274642614942449460486699709246656,84895411886291105919662284815416756667⟩ := by decide +kernel
theorem chunk062_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 24 12 = some ⟨-54526355835039808054905150464943720262,43455601469599525297038326529213761553⟩ := by decide +kernel
theorem chunk062_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 36 12 = some ⟨-72841316318480477119638534368665218732,-21993279357127845585099818012049781903⟩ := by decide +kernel
theorem chunk062_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 48 12 = some ⟨-52562742926574422072768547083215819804,-28794192918284056526370250344249375474⟩ := by decide +kernel

theorem row062 : row 62 = some (R 62) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk062_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 36 12 12 chunk062_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 24 12 24 chunk062_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 12 12 36 chunk062_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 62 0 12 48 chunk062_00 h01
  exact h00
theorem chunk063_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 0 12 = some ⟨-19763714034009699832548707725500974308,35486856568440634238142917462370928332⟩ := by decide +kernel
theorem chunk063_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 12 12 = some ⟨-36525707618229904066195592770544156087,100926721107633335943927314679486521470⟩ := by decide +kernel
theorem chunk063_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 24 12 = some ⟨-40885701258633339004508408546601131693,60082020326619915612097059097303355533⟩ := by decide +kernel
theorem chunk063_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 36 12 = some ⟨-67429945584217954663605906055787348892,-16401062106658178603011332598270989454⟩ := by decide +kernel
theorem chunk063_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 48 12 = some ⟨-52603396430547185495839454902268792020,-28174851378591193549208730470861788702⟩ := by decide +kernel

theorem row063 : row 63 = some (R 63) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk063_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 36 12 12 chunk063_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 24 12 24 chunk063_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 12 12 36 chunk063_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 63 0 12 48 chunk063_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
