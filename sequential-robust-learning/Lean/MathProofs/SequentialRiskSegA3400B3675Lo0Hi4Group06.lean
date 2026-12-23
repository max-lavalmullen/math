import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 0 12 = some ⟨815757526570071051802076096161149658,2820630694803137663468622354975566249⟩ := by decide +kernel
theorem chunk012_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 12 12 = some ⟨5977046246843957037325020065448715290,14460487516639617791986583833978117193⟩ := by decide +kernel
theorem chunk012_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 24 12 = some ⟨12908156376693395735247351100082421603,28162920820625500109980197037847736549⟩ := by decide +kernel
theorem chunk012_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 36 12 = some ⟨17126880923325743122503997308825822778,35408445983287604651023753611412624233⟩ := by decide +kernel
theorem chunk012_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 48 12 = some ⟨16491027374171504862752866088159224779,33305674914995804019343890539643320318⟩ := by decide +kernel
theorem chunk012_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 60 12 = some ⟨12698550973871131722411735215503573139,25148986430438834046127373131239915511⟩ := by decide +kernel
theorem chunk012_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 72 12 = some ⟨8078017978567946711688781518098878524,15876573131965803056565731110420222148⟩ := by decide +kernel
theorem chunk012_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 84 12 = some ⟨4329841845626091464632830102489686550,8570986158320521101286469255556248378⟩ := by decide +kernel
theorem chunk012_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 96 12 = some ⟨1995320624377110717481224778577035244,4002325869174850749190983328999707841⟩ := by decide +kernel
theorem chunk012_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 108 12 = some ⟨797086320025616498788041134096871066,1635691267752333152583147821626045400⟩ := by decide +kernel
theorem chunk012_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 120 12 = some ⟨277072258546081101773901340667219101,587836845838192706046673182603359621⟩ := by decide +kernel
theorem chunk012_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 132 12 = some ⟨84762906977460398850417994858103435,186830517732832948619194597465017798⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk012_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 120 12 12 chunk012_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 108 12 24 chunk012_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 96 12 36 chunk012_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 84 12 48 chunk012_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 72 12 60 chunk012_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 60 12 72 chunk012_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 48 12 84 chunk012_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 36 12 96 chunk012_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 24 12 108 chunk012_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 12 12 120 chunk012_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 12 0 12 132 chunk012_00 h01
  exact h00
theorem chunk013_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 0 12 = some ⟨1003987177663800309884617504767233762,3369325549086636849871529579717489305⟩ := by decide +kernel
theorem chunk013_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 12 12 = some ⟨7425932088197220089259337029920526442,17367504532918243513488694961744512275⟩ := by decide +kernel
theorem chunk013_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 24 12 = some ⟨16083377681815347617450038662854164619,33307882469182636172312544515479367734⟩ := by decide +kernel
theorem chunk013_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 36 12 = some ⟨20847061524448710005730403839312569448,41313898332216034022980902264175382985⟩ := by decide +kernel
theorem chunk013_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 48 12 = some ⟨19930598742213885403551741432936599225,38319539893997576880653423660673325708⟩ := by decide +kernel
theorem chunk013_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 60 12 = some ⟨15122473417180039876417350727920471961,28599329763406563219855365958960395033⟩ := by decide +kernel
theorem chunk013_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 72 12 = some ⟨9478416085815163002054752890249019885,17873663649575222837911305502365123730⟩ := by decide +kernel
theorem chunk013_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 84 12 = some ⟨5009822707954958108821270062633918435,9540553853533749565731879593619513639⟩ := by decide +kernel
theorem chunk013_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 96 12 = some ⟨2279084382737420203210924088339773401,4424063350840795212927572177823812697⟩ := by decide +kernel
theorem chunk013_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 108 12 = some ⟨897391996099145714310366460781683691,1795199334693472184370883171805000333⟩ := by decide +kernel
theorem chunk013_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 120 12 = some ⟨308375588581010598517371269769551611,641073979682083757324769297223241319⟩ := by decide +kernel
theorem chunk013_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 132 12 = some ⟨93331841057391142814799916036614373,202513951195317014905010892255593847⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk013_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 120 12 12 chunk013_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 108 12 24 chunk013_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 96 12 36 chunk013_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 84 12 48 chunk013_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 72 12 60 chunk013_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 60 12 72 chunk013_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 48 12 84 chunk013_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 36 12 96 chunk013_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 24 12 108 chunk013_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 12 12 120 chunk013_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 13 0 12 132 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
