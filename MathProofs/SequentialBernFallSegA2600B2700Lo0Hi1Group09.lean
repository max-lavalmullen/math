import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 18 0 12 = some ⟨633114819890310728115869920204533948,1451387840585674366240685978506468172⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 18 12 12 = some ⟨4679481778215587038446093786910578253,8226554180317919991917590656377717992⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 18 24 12 = some ⟨10899581834319912648953014362291931351,18048442379665124288157585373906971920⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 18 36 12 = some ⟨16037395458793203043564276744481055466,26848574817769840306871064907274729747⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk018_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 18 24 12 12 chunk018_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 18 12 12 24 chunk018_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 18 0 12 36 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 19 0 12 = some ⟨727196483883316042963074668404018503,1634471169091302260686601166397289844⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 19 12 12 = some ⟨5324675560543259116079083523583933162,9258476100845822226845073557437301117⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 19 24 12 = some ⟨12302787246092909633655743809719522478,20129052331764984290544695606945571022⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 19 36 12 = some ⟨17947818859425921437996540889719347084,29721527688634567407008253456247847991⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk019_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 19 24 12 12 chunk019_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 19 12 12 24 chunk019_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 19 0 12 36 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
