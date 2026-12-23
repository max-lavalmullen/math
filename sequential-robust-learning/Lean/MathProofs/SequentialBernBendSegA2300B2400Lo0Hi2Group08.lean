import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 16 0 12 = some ⟨-21144236111741398071362405474327450710,1847063743198012865224982221023983796⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 16 12 12 = some ⟨-77384516140101265505306296235047079483,-8084696544145667230126564295390579386⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 16 24 12 = some ⟨-74234152374073554289154982013639372550,-14749986835880831807650396999062886869⟩ := by decide +kernel
theorem chunk016_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 16 36 12 = some ⟨-31740488556144132103966675448942203195,-6021272355548183996903756841475205826⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk016_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 16 24 12 12 chunk016_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 16 12 12 24 chunk016_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 16 0 12 36 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 17 0 12 = some ⟨-27429683592207737423539092444005180559,315377163524299766164800373175722319⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 17 12 12 = some ⟨-97386672357541675219643301555821487732,-15178758763312829811804815145436222468⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 17 24 12 = some ⟨-87576315953503927566038152914522165905,-21861756158642524293736477641872424024⟩ := by decide +kernel
theorem chunk017_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 17 36 12 = some ⟨-35855288508013283852643704552127132908,-8457170950669987552906002587617582045⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk017_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 17 24 12 12 chunk017_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 17 12 12 24 chunk017_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 17 0 12 36 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
