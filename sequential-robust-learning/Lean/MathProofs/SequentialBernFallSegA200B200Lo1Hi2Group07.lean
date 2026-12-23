import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 14 0 12 = some ⟨-7348802080352706587692452454187299034,-5048534484102309054251455783245447750⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 14 12 12 = some ⟨-7944286512073557471442040032918580738,-5513463495967351921629064434404470828⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 14 24 12 = some ⟨-7552243092517670898809563373268432742,-5270692242857820864419355342715996309⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 14 36 12 = some ⟨-6429559167975989633788796639184241265,-4499950640810686015968975978989999065⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk014_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 14 24 12 12 chunk014_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 14 12 12 24 chunk014_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 14 0 12 36 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 15 0 12 = some ⟨-8891433059051760686886988226498429993,-6197528133485657127608016025014226458⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 15 12 12 = some ⟨-9549135697661894578495822506899377727,-6749177933287698128555338855498151095⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 15 24 12 = some ⟨-9093520228505512648601102825322694150,-6453820756128696315638652319699628901⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 15 36 12 = some ⟨-7721999462697879435464005010360052111,-5490838060905892607735235238268662412⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk015_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 15 24 12 12 chunk015_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 15 12 12 24 chunk015_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 15 0 12 36 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
