import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 0 12 = some ⟨6260815411783159095736888805343132954,18410789378100857139567820284576060370⟩ := by decide +kernel
theorem chunk034_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 12 12 = some ⟨40282182958239206673077950602320129087,80016549871680195087034751154958593632⟩ := by decide +kernel
theorem chunk034_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 24 12 = some ⟨75192953708983562432514267964386046306,120526026146195241120079421758580741865⟩ := by decide +kernel
theorem chunk034_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 36 12 = some ⟨84816572576376588499044162344532487522,118981577642482741183923645876072872377⟩ := by decide +kernel
theorem chunk034_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 48 12 = some ⟨71260979229874457189615575564182184700,91653448940149626238663539927650651401⟩ := by decide +kernel
theorem chunk034_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 60 12 = some ⟨46942909008309998643517442353228044240,60034689342967722141983307525438496769⟩ := by decide +kernel
theorem chunk034_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 72 12 = some ⟨24735537980025608119108616610007087573,34677368298553316236908752457876779016⟩ := by decide +kernel
theorem chunk034_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 84 12 = some ⟨11077981632857578224163375238705453226,17094739397683879497985295913124998461⟩ := by decide +kernel
theorem chunk034_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 96 12 = some ⟨4278783327332408599777957523291073683,7278130472642231999065320790698808786⟩ := by decide +kernel
theorem chunk034_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 108 12 = some ⟨1432284674009010476432408931560798836,2691865419931586735633021756011953466⟩ := by decide +kernel
theorem chunk034_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 120 12 = some ⟨420221865039450050426800119396669613,870854057863550170498528962214836005⟩ := by decide +kernel
theorem chunk034_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 132 12 = some ⟨108714207787075331248676360429555390,247740000379660459170784388321969566⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk034_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 120 12 12 chunk034_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 108 12 24 chunk034_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 96 12 36 chunk034_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 84 12 48 chunk034_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 72 12 60 chunk034_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 60 12 72 chunk034_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 48 12 84 chunk034_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 36 12 96 chunk034_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 24 12 108 chunk034_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 12 12 120 chunk034_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 34 0 12 132 chunk034_00 h01
  exact h00
theorem chunk035_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 0 12 = some ⟨6333663478823290537400696677907862248,18634780172562667765710277557872957504⟩ := by decide +kernel
theorem chunk035_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 12 12 = some ⟨40388867349079367302982374103600879160,80599210640867417161127758343601845681⟩ := by decide +kernel
theorem chunk035_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 24 12 = some ⟨74929944314206921699114757673058678391,120743202803113173071566017978686934605⟩ := by decide +kernel
theorem chunk035_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 36 12 = some ⟨84340190309647116019625081573008862610,119187574435309720677035145224022142781⟩ := by decide +kernel
theorem chunk035_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 48 12 = some ⟨70649939124862254395748846200531834514,92042577523101355430586024296255649114⟩ := by decide +kernel
theorem chunk035_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 60 12 = some ⟨46887494898869124544034330283606196308,59806336838104762423928887458940720267⟩ := by decide +kernel
theorem chunk035_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 72 12 = some ⟨24661836807242303290109359705405307625,34463478185254890243267645604944907922⟩ := by decide +kernel
theorem chunk035_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 84 12 = some ⟨10993355414015039232179145779475291012,16969832295473466579841290381190987620⟩ := by decide +kernel
theorem chunk035_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 96 12 = some ⟨4218325978438785865212238380440034005,7198979046951339386322158376064334180⟩ := by decide +kernel
theorem chunk035_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 108 12 = some ⟨1403469043362852358496775489341882026,2651255239035610894928170801955998236⟩ := by decide +kernel
theorem chunk035_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 120 12 = some ⟨409671441289140480001763454734450404,852472433676988395628395700975808946⟩ := by decide +kernel
theorem chunk035_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 132 12 = some ⟨105142173787303236374360168288457453,241580106185549947687853268169527619⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk035_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 120 12 12 chunk035_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 108 12 24 chunk035_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 96 12 36 chunk035_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 84 12 48 chunk035_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 72 12 60 chunk035_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 60 12 72 chunk035_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 48 12 84 chunk035_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 36 12 96 chunk035_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 24 12 108 chunk035_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 12 12 120 chunk035_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 35 0 12 132 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
