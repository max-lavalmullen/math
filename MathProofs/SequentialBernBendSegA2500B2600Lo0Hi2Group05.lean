import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 0 12 = some ⟨229555252161357742515011404264015915,569937576381656420529697272991710565⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 12 12 = some ⟨1462792363871414583025616598994990514,2950452346085964973417225762499860178⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 24 12 = some ⟨2540369438278171623713458352550479813,5288505939109547705843005238826474402⟩ := by decide +kernel
theorem chunk010_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 36 12 = some ⟨2503951007466919393920558902127558121,5622157754748114851922502453120377693⟩ := by decide +kernel
theorem chunk010_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 48 12 = some ⟨1704551271516628241118760709375170178,4209507494741930828877260450549640198⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk010_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 36 12 12 chunk010_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 24 12 24 chunk010_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 12 12 36 chunk010_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 10 0 12 48 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 0 12 = some ⟨271223017947846266448593119826418838,710212273507871057418074213038695308⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 12 12 = some ⟨1743216902713200548343472760700904204,3620334318907561158101423172051335782⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 24 12 = some ⟨2940033724513487262739175425058787602,6314906126203074033953673890047922562⟩ := by decide +kernel
theorem chunk011_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 36 12 = some ⟨2776086747449409460965544862017207492,6548955025063317029158687349522035588⟩ := by decide +kernel
theorem chunk011_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 48 12 = some ⟨1812706064928082653068312935160948521,4752080566767509609406190205703897860⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk011_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 36 12 12 chunk011_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 24 12 24 chunk011_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 12 12 36 chunk011_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 11 0 12 48 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
