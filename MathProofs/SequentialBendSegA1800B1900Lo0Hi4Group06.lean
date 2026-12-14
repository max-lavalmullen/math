import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 0 12 = some ⟨-7104667484541442441817878594648830076,17563719962078615384746634507724343512⟩ := by decide +kernel
theorem chunk012_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 12 12 = some ⟨-16133812037045454185241879029104580432,41604997924973898810947301074806225106⟩ := by decide +kernel
theorem chunk012_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 24 12 = some ⟨-24477351680070949256055300880983389541,31931817179700872567768596483122505392⟩ := by decide +kernel
theorem chunk012_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 36 12 = some ⟨-11117252909762532447909334607931705039,13581875907435206646716793028650761627⟩ := by decide +kernel
theorem chunk012_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 48 12 = some ⟨-1843131534507044054528262315146260520,2859308996280825709541403165489443257⟩ := by decide +kernel
theorem chunk012_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 60 12 = some ⟨-145232454124568537681114494322631354,323129158371839618133368694922493107⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk012_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 48 12 12 chunk012_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 36 12 24 chunk012_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 24 12 36 chunk012_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 12 12 48 chunk012_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 12 0 12 60 chunk012_00 h01
  exact h00
theorem chunk013_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 0 12 = some ⟨-12779066764963737585115875156683952271,18995882851157822409813530414203043590⟩ := by decide +kernel
theorem chunk013_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 12 12 = some ⟨-30853218364805535683286495431833364737,37796972522864710786324858159986372063⟩ := by decide +kernel
theorem chunk013_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 24 12 = some ⟨-33763515352605381147036251237855076828,28912703641108144494350068527728595077⟩ := by decide +kernel
theorem chunk013_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 36 12 = some ⟨-12350834290737498413105967687641177322,13087330584516685379950374095819772723⟩ := by decide +kernel
theorem chunk013_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 48 12 = some ⟨-1752050244999773913843681353681184547,2729560079857116909016033925068916040⟩ := by decide +kernel
theorem chunk013_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 60 12 = some ⟨-117420137202439748892214880329822789,299619414647413557584583761714780331⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk013_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 48 12 12 chunk013_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 36 12 24 chunk013_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 24 12 36 chunk013_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 12 12 48 chunk013_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 13 0 12 60 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
