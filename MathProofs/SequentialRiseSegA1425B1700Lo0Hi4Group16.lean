import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 0 12 = some ⟨-46456828451099422774461170594087017967,2155525290336259158071893982300790237⟩ := by decide +kernel
theorem chunk032_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 12 12 = some ⟨-177648938866259477356399565713505411659,-526750820005534592446754012869112397⟩ := by decide +kernel
theorem chunk032_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 24 12 = some ⟨-209353271832479628432299805512544725028,-9258691134259376125975809558970260379⟩ := by decide +kernel
theorem chunk032_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 36 12 = some ⟨-149110272007122357158955789175530308458,-23529988729707364273018896379660137370⟩ := by decide +kernel
theorem chunk032_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 48 12 = some ⟨-77320071151876448295787153749801398928,-16425142599698952439486360373935125131⟩ := by decide +kernel
theorem chunk032_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 60 12 = some ⟨-27221158336160610132486099418299202626,-6019577588392486950211283781515024003⟩ := by decide +kernel
theorem chunk032_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 72 12 = some ⟨-6859159862846384981000564678143466610,-1455288946948082955400789312317232307⟩ := by decide +kernel
theorem chunk032_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 84 12 = some ⟨-1306788041124846991834121920076779181,-255596856681305918144089469257495843⟩ := by decide +kernel
theorem chunk032_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 96 12 = some ⟨-196395944050981882290932705186773438,-34818082236033494982994594323339673⟩ := by decide +kernel
theorem chunk032_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 108 12 = some ⟨-24043397303152828003377592049734834,-3814217605295328153712710755369768⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk032_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 96 12 12 chunk032_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 84 12 24 chunk032_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 72 12 36 chunk032_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 60 12 48 chunk032_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 48 12 60 chunk032_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 36 12 72 chunk032_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 24 12 84 chunk032_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 12 12 96 chunk032_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 32 0 12 108 chunk032_00 h01
  exact h00
theorem chunk033_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 0 12 = some ⟨-46373399824822451071171564136078491330,7484046363117516407643581419296153718⟩ := by decide +kernel
theorem chunk033_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 12 12 = some ⟨-174916954306394871584457694321464464254,19180446647426607432942736310887268176⟩ := by decide +kernel
theorem chunk033_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 24 12 = some ⟨-205988183325568675593643678270696150599,6685144455130059846290282538573362785⟩ := by decide +kernel
theorem chunk033_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 36 12 = some ⟨-146044306287354440952949495661803270046,-17981829408901407992344087552806782414⟩ := by decide +kernel
theorem chunk033_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 48 12 = some ⟨-76666359643972779969827375361776856263,-15784482224193969515502105480576478228⟩ := by decide +kernel
theorem chunk033_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 60 12 = some ⟨-27058296308616563027390842095116039415,-5994636139992477460949889569393583974⟩ := by decide +kernel
theorem chunk033_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 72 12 = some ⟨-6750030134187059111440678578550119719,-1443697250235649782982573916210460112⟩ := by decide +kernel
theorem chunk033_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 84 12 = some ⟨-1262937233897644438249138208589088270,-249389272336955578731471468052532391⟩ := by decide +kernel
theorem chunk033_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 96 12 = some ⟨-185920551442827547139234134240461126,-33143612776450417705433288005999249⟩ := by decide +kernel
theorem chunk033_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 108 12 = some ⟨-22263811948102196550136269774535299,-3533829940189287575659944098205812⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk033_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 96 12 12 chunk033_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 84 12 24 chunk033_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 72 12 36 chunk033_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 60 12 48 chunk033_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 48 12 60 chunk033_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 36 12 72 chunk033_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 24 12 84 chunk033_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 12 12 96 chunk033_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 33 0 12 108 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
