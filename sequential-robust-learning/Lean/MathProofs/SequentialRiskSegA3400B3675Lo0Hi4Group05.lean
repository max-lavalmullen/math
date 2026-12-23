import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 0 12 = some ⟨466536671249609668127562276801309382,1754573463163051221393862704871190083⟩ := by decide +kernel
theorem chunk010_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 12 12 = some ⟨3589999226272961566230987410506878732,9323899985160934545344787836967683381⟩ := by decide +kernel
theorem chunk010_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 24 12 = some ⟨7850542148003014922891256304288961996,18808312230163420896114803171897332974⟩ := by decide +kernel
theorem chunk010_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 36 12 = some ⟨10528722961196203132211861397498970926,24337031906387353675814561953872012600⟩ := by decide +kernel
theorem chunk010_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 48 12 = some ⟨10445472443897798904317183074506567802,23538598847966392799853039273805236415⟩ := by decide +kernel
theorem chunk010_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 60 12 = some ⟨8257502194922147694693434309263533305,18274417810715242226167091944692800080⟩ := by decide +kernel
theorem chunk010_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 72 12 = some ⟨5404085908167274687546850164809077459,11831575055843822731020370351230905438⟩ := by decide +kernel
theorem chunk010_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 84 12 = some ⟨2991982876108902699411963136061020411,6522740169163907280151419952951009742⟩ := by decide +kernel
theorem chunk010_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 96 12 = some ⟨1417460755235261694413883274445172523,3103457715429695408868838294339977456⟩ := by decide +kernel
theorem chunk010_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 108 12 = some ⟨582427737599769567416275541595223127,1288269238358611332683324258878540268⟩ := by decide +kernel
theorem chunk010_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 120 12 = some ⟨208272683667231189855671492568814604,470024581092031626345249666652919678⟩ := by decide +kernel
theorem chunk010_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 132 12 = some ⟨65235369403375618696500773644027949,151221992122991893770264505634675395⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk010_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 120 12 12 chunk010_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 108 12 24 chunk010_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 96 12 36 chunk010_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 84 12 48 chunk010_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 72 12 60 chunk010_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 60 12 72 chunk010_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 48 12 84 chunk010_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 36 12 96 chunk010_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 24 12 108 chunk010_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 12 12 120 chunk010_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 10 0 12 132 chunk010_00 h01
  exact h00
theorem chunk011_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 0 12 = some ⟨619029405951895125478770564759296908,2279784529264956733594269415440787277⟩ := by decide +kernel
theorem chunk011_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 12 12 = some ⟨4696829918980627934525628091340825350,11801614362779385373599054051063592693⟩ := by decide +kernel
theorem chunk011_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 24 12 = some ⟨10239121328553866572178803385163985704,23340937381970370621604671442767231625⟩ := by decide +kernel
theorem chunk011_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 36 12 = some ⟨13570287894325867269975013677376096222,29730200153096483160075700032632396773⟩ := by decide +kernel
theorem chunk011_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 48 12 = some ⟨13306204411065996176191156709303170195,28347699527462776170215065987573143380⟩ := by decide +kernel
theorem chunk011_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 60 12 = some ⟨10402858895593844370338514829788004980,21711137551936000813600855007152843144⟩ := by decide +kernel
theorem chunk011_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 72 12 = some ⟨6692543780910207869462507593875435996,13868925558668529254431308702611168820⟩ := by decide +kernel
theorem chunk011_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 84 12 = some ⟨3649150779163450835719555778926043656,7553606927281297487352812417503938839⟩ := by decide +kernel
theorem chunk011_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 96 12 = some ⟨1705704253638364310127796658932940884,3556838001080223261074034449738764198⟩ := by decide +kernel
theorem chunk011_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 108 12 = some ⟨689795625680319669591848127584953342,1465791370352779596003904386592655587⟩ := by decide +kernel
theorem chunk011_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 120 12 = some ⟨243308910342128818594310169247106812,530680126123219461718184331240534737⟩ := by decide +kernel
theorem chunk011_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 132 12 = some ⟨75326476118463545253876403152938695,169649821544711661968233064047705848⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk011_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 120 12 12 chunk011_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 108 12 24 chunk011_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 96 12 36 chunk011_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 84 12 48 chunk011_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 72 12 60 chunk011_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 60 12 72 chunk011_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 48 12 84 chunk011_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 36 12 96 chunk011_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 24 12 108 chunk011_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 12 12 120 chunk011_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 11 0 12 132 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
