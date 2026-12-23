import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 0 12 = some ⟨1729652585538044748048107664636577968,5532902068841985865160991857149812626⟩ := by decide +kernel
theorem chunk016_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 12 12 = some ⟨12550023688891955841653588823410669745,27550220137159746269080694791307467383⟩ := by decide +kernel
theorem chunk016_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 24 12 = some ⟨26920759930351911282307016250027634317,50002856879871851574169768321478812702⟩ := by decide +kernel
theorem chunk016_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 36 12 = some ⟨33849808045712449201296379654759037495,59445654913373231197403060607263091581⟩ := by decide +kernel
theorem chunk016_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 48 12 = some ⟨31091588448765097193284083888954414337,53143799149689140828417296606793212710⟩ := by decide +kernel
theorem chunk016_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 60 12 = some ⟨22615439419699957794599283535463179942,38374844219785038544900418439576656187⟩ := by decide +kernel
theorem chunk016_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 72 12 = some ⟨13592213126323638497779263095296993725,23326164066557207852552005088167703971⟩ := by decide +kernel
theorem chunk016_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 84 12 = some ⟨6920640319823996753300914521852386584,12203363714738729378190477133626048240⟩ := by decide +kernel
theorem chunk016_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 96 12 = some ⟨3031570837978451044285216817085144152,5547538281457229847333821185291681441⟩ := by decide +kernel
theorem chunk016_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 108 12 = some ⟨1154406616397114341265214607941231328,2211969582263657122416562797109808158⟩ := by decide +kernel
theorem chunk016_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 120 12 = some ⟨384715958014316544350189615219590270,777580947438072383839395072589019370⟩ := by decide +kernel
theorem chunk016_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 132 12 = some ⟨112843396001647575874554532971294465,241728979365322950866776939973874165⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk016_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 120 12 12 chunk016_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 108 12 24 chunk016_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 96 12 36 chunk016_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 84 12 48 chunk016_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 72 12 60 chunk016_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 60 12 72 chunk016_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 48 12 84 chunk016_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 36 12 96 chunk016_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 24 12 108 chunk016_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 12 12 120 chunk016_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 16 0 12 132 chunk016_00 h01
  exact h00
theorem chunk017_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 0 12 = some ⟨1997049772598024920398949198475725065,6292228014190496454544709513578397201⟩ := by decide +kernel
theorem chunk017_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 12 12 = some ⟨14506774954339012534133023310373675740,31308383457633650340028832188739576012⟩ := by decide +kernel
theorem chunk017_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 24 12 = some ⟨30918187327437673868167402033552409387,55939065622096006044442337852212895074⟩ := by decide +kernel
theorem chunk017_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 36 12 = some ⟨38477745633440478649046115997250153433,65437968644316187448407781864742488091⟩ := by decide +kernel
theorem chunk017_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 48 12 = some ⟨34873469737342323172861721600089450907,57835988568456440157967766628508310848⟩ := by decide +kernel
theorem chunk017_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 60 12 = some ⟨25077290018395911392963481683106636965,41458159098805151131758159015494133272⟩ := by decide +kernel
theorem chunk017_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 72 12 = some ⟨14884785634610148131590416578575440245,25035942414543341836734585657057842687⟩ := by decide +kernel
theorem chunk017_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 84 12 = some ⟨7496045413670295146148481747683179304,13005140390382354758320628607313768606⟩ := by decide +kernel
theorem chunk017_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 96 12 = some ⟨3245144692851143505165462761920926123,5878772907092149459091460363034285607⟩ := by decide +kernel
theorem chunk017_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 108 12 = some ⟨1223588627475638480703737528082849389,2335271060624654217385383996580523408⟩ := by decide +kernel
theorem chunk017_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 120 12 = some ⟨404312432560009497797881480637578733,816960889334744515045027058974957399⟩ := by decide +kernel
theorem chunk017_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 132 12 = some ⟨117587754544259237615623531743452716,252524939057327117083456059292692105⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk017_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 120 12 12 chunk017_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 108 12 24 chunk017_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 96 12 36 chunk017_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 84 12 48 chunk017_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 72 12 60 chunk017_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 60 12 72 chunk017_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 48 12 84 chunk017_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 36 12 96 chunk017_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 24 12 108 chunk017_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 12 12 120 chunk017_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 17 0 12 132 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
