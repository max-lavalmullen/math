import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 0 12 = some ⟨21891419194801706736677561098434851442,65436640749462430696849251592511527121⟩ := by decide +kernel
theorem chunk014_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 12 12 = some ⟨67902098814884079075851538220284805014,118011457386273197124288152522342278976⟩ := by decide +kernel
theorem chunk014_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 24 12 = some ⟨35001108079414700833532415295220500541,57766392802959260855614322922826288304⟩ := by decide +kernel
theorem chunk014_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 36 12 = some ⟨6121539865348578412528208036444991569,14066907389343102733722182204953412240⟩ := by decide +kernel
theorem chunk014_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 48 12 = some ⟨494860177386178113994712415503202518,1616755594742097031932128121486766833⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk014_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 36 12 12 chunk014_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 24 12 24 chunk014_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 12 12 36 chunk014_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 14 0 12 48 chunk014_00 h01
  exact h00
theorem chunk015_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 0 12 = some ⟨21979625019650782957969463612368661794,65752656650576551204351696900919018974⟩ := by decide +kernel
theorem chunk015_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 12 12 = some ⟨66768429419290027871713997920747639386,117779089684115839799600517003184012749⟩ := by decide +kernel
theorem chunk015_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 24 12 = some ⟨34985350717416075291523822206287110795,56898193519003566250143674919695911897⟩ := by decide +kernel
theorem chunk015_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 36 12 = some ⟨6105287875986151303871072043359881562,13866840124494207861062510715075343606⟩ := by decide +kernel
theorem chunk015_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 48 12 = some ⟨485687800091045756057640270386182108,1586206522042112544138502499480303440⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk015_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 36 12 12 chunk015_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 24 12 24 chunk015_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 12 12 36 chunk015_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 15 0 12 48 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
