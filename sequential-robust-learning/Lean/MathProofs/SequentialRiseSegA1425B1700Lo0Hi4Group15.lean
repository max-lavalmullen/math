import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 0 12 = some ⟨-45068164891854342565986167388156036551,-2219196775301797340214869662068090355⟩ := by decide +kernel
theorem chunk030_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 12 12 = some ⟨-176175927929108657210322201013834621247,-17366188048832556541709559355891384530⟩ := by decide +kernel
theorem chunk030_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 24 12 = some ⟨-210341061591951650120481144882414890851,-29168650477486128672013080496781748801⟩ := by decide +kernel
theorem chunk030_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 36 12 = some ⟨-152432936570006180809473189427197547861,-31244349517166363674137557270463953013⟩ := by decide +kernel
theorem chunk030_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 48 12 = some ⟨-77981878208812527773700025894671850333,-17197253450563479019176789212056350421⟩ := by decide +kernel
theorem chunk030_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 60 12 = some ⟨-27562514249616006023180878044387489263,-5990331032067450320667610580390688498⟩ := by decide +kernel
theorem chunk030_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 72 12 = some ⟨-7132878253608696636221717541708492278,-1463992069347756907516160705465530735⟩ := by decide +kernel
theorem chunk030_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 84 12 = some ⟨-1408664603512377906495314640308395652,-266944686900287592944472329556758248⟩ := by decide +kernel
theorem chunk030_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 96 12 = some ⟨-221536371097377947848737488602473170,-38181373081322644969924561833790848⟩ := by decide +kernel
theorem chunk030_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 108 12 = some ⟨-28427855755016268326493508537083712,-4409680165187210431029497054938490⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk030_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 96 12 12 chunk030_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 84 12 24 chunk030_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 72 12 36 chunk030_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 60 12 48 chunk030_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 48 12 60 chunk030_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 36 12 72 chunk030_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 24 12 84 chunk030_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 12 12 96 chunk030_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 30 0 12 108 chunk030_00 h01
  exact h00
theorem chunk031_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 0 12 = some ⟨-46279606480280204447029697115154028374,-371883695426303337345311237444786911⟩ := by decide +kernel
theorem chunk031_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 12 12 = some ⟨-177902352128209335761141242163632277318,-9898381153333991228673666939291552847⟩ := by decide +kernel
theorem chunk031_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 24 12 = some ⟨-210590333815842566883633448626979558886,-20359103881598838811421093721822922237⟩ := by decide +kernel
theorem chunk031_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 36 12 = some ⟨-151047678770049431064052581652967353970,-27839254445226659112135942324047832577⟩ := by decide +kernel
theorem chunk031_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 48 12 = some ⟨-77467037566152137866015650298344620950,-16887599522391692830343516526890559931⟩ := by decide +kernel
theorem chunk031_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 60 12 = some ⟨-27290182981976984705125408007842533877,-6005744034011484208457393075019522805⟩ := by decide +kernel
theorem chunk031_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 72 12 = some ⟨-6957627539524665293662967112432205822,-1457343644628142484710999813928715918⟩ := by decide +kernel
theorem chunk031_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 84 12 = some ⟨-1349892390732843348598266886368368153,-261152335099939582697445264714388542⟩ := by decide +kernel
theorem chunk031_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 96 12 = some ⟨-207492671563720025392181864722527611,-36383181703252793062649689539334256⟩ := by decide +kernel
theorem chunk031_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 108 12 = some ⟨-25978132053332746588502886414195911,-4091143606020074912656206682852870⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk031_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 96 12 12 chunk031_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 84 12 24 chunk031_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 72 12 36 chunk031_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 60 12 48 chunk031_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 48 12 60 chunk031_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 36 12 72 chunk031_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 24 12 84 chunk031_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 12 12 96 chunk031_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 31 0 12 108 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
