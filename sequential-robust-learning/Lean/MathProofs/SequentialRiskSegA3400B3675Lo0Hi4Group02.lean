import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 0 12 = some ⟨24035998030042799066810581856831691,211999383554697952424776867630979435⟩ := by decide +kernel
theorem chunk004_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 12 12 = some ⟨199528202004336154545323758480472178,1126506937555683532777625270993046833⟩ := by decide +kernel
theorem chunk004_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 24 12 = some ⟨464735202882076994691443083427533318,2364812761107045356655629267493583220⟩ := by decide +kernel
theorem chunk004_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 36 12 = some ⟨664978818271225791754520875445758127,3217582510160921301287083280541473757⟩ := by decide +kernel
theorem chunk004_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 48 12 = some ⟨696799666197554838412997183677043523,3352900509719433788663280730492674384⟩ := by decide +kernel
theorem chunk004_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 60 12 = some ⟨587713459527005840385316417859035451,2816751110964861555638456604500928624⟩ := by decide +kernel
theorem chunk004_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 72 12 = some ⟨416409045353942959224102392614330980,1987459078168893857917004514137090200⟩ := by decide +kernel
theorem chunk004_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 84 12 = some ⟨248805848409268068871642883202680723,1188998856977552111520654127965752818⟩ := by decide +kernel
theorem chunk004_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 96 12 = some ⟨128466034368410559271671263858536245,613966911399674520343989088358714360⟩ := by decide +kernel
theorem chunk004_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 108 12 = some ⟨57700059873721174393342882710782199,274491672674899814833907504239690522⟩ := by decide +kernel
theorem chunk004_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 120 12 = some ⟨22555974744870795149528529705258320,107577538404245539155010506656386943⟩ := by decide +kernel
theorem chunk004_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 132 12 = some ⟨7759269211714137599191973060959299,36872137224272996855855274475727250⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk004_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 120 12 12 chunk004_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 108 12 24 chunk004_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 96 12 36 chunk004_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 84 12 48 chunk004_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 72 12 60 chunk004_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 60 12 72 chunk004_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 48 12 84 chunk004_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 36 12 96 chunk004_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 24 12 108 chunk004_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 12 12 120 chunk004_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 4 0 12 132 chunk004_00 h01
  exact h00
theorem chunk005_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 0 12 = some ⟨52492349216425511857063715114029215,347967401020921674630639151331184185⟩ := by decide +kernel
theorem chunk005_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 12 12 = some ⟨418103406552339514360384324147740568,1862766311078187242281361665063480642⟩ := by decide +kernel
theorem chunk005_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 24 12 = some ⟨967046120236026630183616891138749694,3858421838761844710454414004188585294⟩ := by decide +kernel
theorem chunk005_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 36 12 = some ⟨1353597744639149414704440636334996769,5253863227646736869923313061832720942⟩ := by decide +kernel
theorem chunk005_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 48 12 = some ⟨1411770424720703931167435230238986415,5409359830171202475562960540986816243⟩ := by decide +kernel
theorem chunk005_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 60 12 = some ⟨1185844187816034915151244638306019479,4508239972679271897673715695081080871⟩ := by decide +kernel
theorem chunk005_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 72 12 = some ⟨825015289043566934903836152587682987,3127861969066694182984860515398366189⟩ := by decide +kernel
theorem chunk005_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 84 12 = some ⟨491063564033795871168053163129845060,1847403437803153594376139349856332947⟩ := by decide +kernel
theorem chunk005_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 96 12 = some ⟨249975312768861656387744542594913539,937258898479500629029857689782212784⟩ := by decide +kernel
theorem chunk005_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 108 12 = some ⟨111061389910486362821518880373583195,413036192053839921659036942898868330⟩ := by decide +kernel
theorem chunk005_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 120 12 = some ⟨42833246803387141436318489974434968,159354298038358775592893387012798992⟩ := by decide +kernel
theorem chunk005_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 132 12 = some ⟨14530494808968340874741047369036398,53942929524307656948632307976187055⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk005_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 120 12 12 chunk005_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 108 12 24 chunk005_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 96 12 36 chunk005_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 84 12 48 chunk005_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 72 12 60 chunk005_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 60 12 72 chunk005_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 48 12 84 chunk005_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 36 12 96 chunk005_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 24 12 108 chunk005_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 12 12 120 chunk005_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 5 0 12 132 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
