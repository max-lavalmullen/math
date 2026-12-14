import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 0 12 = some ⟨6317949255958262731938653162476018471,18831836204184751215132938393696672591⟩ := by decide +kernel
theorem chunk036_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 12 12 = some ⟨40355241944639325692173995232319199208,80779029384619225048027242022972004017⟩ := by decide +kernel
theorem chunk036_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 24 12 = some ⟨74608681365631023615145763576660458736,120523093631144330119811909148519025946⟩ := by decide +kernel
theorem chunk036_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 36 12 = some ⟨83780231374569593783737288586280740217,119061335006930656228314620870253549243⟩ := by decide +kernel
theorem chunk036_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 48 12 = some ⟨70172101057770158698505125828619714501,92098745276501760157975236465934600964⟩ := by decide +kernel
theorem chunk036_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 60 12 = some ⟨46784958681311581528774513281895254835,59507930716445129590742706421814001261⟩ := by decide +kernel
theorem chunk036_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 72 12 = some ⟨24655240522113763830360198327405802457,34147538342310055311964976115824163175⟩ := by decide +kernel
theorem chunk036_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 84 12 = some ⟨10946940665129587960691627808885299048,16785158110986579695031992202932978748⟩ := by decide +kernel
theorem chunk036_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 96 12 = some ⟨4171381724472880309070446880974342253,7094303844696332739156315073195387821⟩ := by decide +kernel
theorem chunk036_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 108 12 = some ⟨1381673878329553878568861303488099375,2598530124367593379407864825239413867⟩ := by decide +kernel
theorem chunk036_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 120 12 = some ⟨399982338969881777513630794448612189,833156226890644770214292162898382504⟩ := by decide +kernel
theorem chunk036_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 132 12 = some ⟨102188591445183856472025680605545802,234597701133616757164720361293655879⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk036_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 120 12 12 chunk036_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 108 12 24 chunk036_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 96 12 36 chunk036_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 84 12 48 chunk036_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 72 12 60 chunk036_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 60 12 72 chunk036_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 48 12 84 chunk036_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 36 12 96 chunk036_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 24 12 108 chunk036_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 12 12 120 chunk036_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 36 0 12 132 chunk036_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
