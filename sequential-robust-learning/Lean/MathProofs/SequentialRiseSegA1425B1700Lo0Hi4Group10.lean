import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 0 12 = some ⟨-21360601313670953524551390609728145893,-3909968074277910926635184319210898965⟩ := by decide +kernel
theorem chunk020_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 12 12 = some ⟨-92482849358064572278928591167653408596,-25515223543367761673981584492503857421⟩ := by decide +kernel
theorem chunk020_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 24 12 = some ⟨-134148168004012207278944227516338049020,-38527875875248721939082246835946718266⟩ := by decide +kernel
theorem chunk020_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 36 12 = some ⟨-117088377033174286566179773534502406198,-29762826257515823555354284256627814797⟩ := by decide +kernel
theorem chunk020_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 48 12 = some ⟨-68050138040414589075778040140773550185,-14628943102219077603156515144783096002⟩ := by decide +kernel
theorem chunk020_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 60 12 = some ⟨-28549127332378755379239637982337654687,-5343676821166696152324963764640609148⟩ := by decide +kernel
theorem chunk020_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 72 12 = some ⟨-9119044738085097103653296248974865558,-1518840902021315425777352142141751968⟩ := by decide +kernel
theorem chunk020_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 84 12 = some ⟨-2289715924515986708946697173612358170,-344472070169458251782056598997428347⟩ := by decide +kernel
theorem chunk020_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 96 12 = some ⟨-463423064706398541750352225404263213,-63400965507695628465845533908260923⟩ := by decide +kernel
theorem chunk020_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 108 12 = some ⟨-76793947479305140010499912885830303,-9606013597166295911811973297872021⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk020_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 96 12 12 chunk020_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 84 12 24 chunk020_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 72 12 36 chunk020_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 60 12 48 chunk020_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 48 12 60 chunk020_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 36 12 72 chunk020_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 24 12 84 chunk020_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 12 12 96 chunk020_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 20 0 12 108 chunk020_00 h01
  exact h00
theorem chunk021_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 0 12 = some ⟨-23796431481501411055590773270170882788,-4446827323200404459587680561772909858⟩ := by decide +kernel
theorem chunk021_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 12 12 = some ⟨-102734230864218344825919095538341182129,-28004461405427807374106172888840567948⟩ := by decide +kernel
theorem chunk021_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 24 12 = some ⟨-145253270732037658283219375960209321854,-41856840434620532786796140687452221624⟩ := by decide +kernel
theorem chunk021_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 36 12 = some ⟨-124208276780309504082599125480596287364,-31729612567537340928029921231168298001⟩ := by decide +kernel
theorem chunk021_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 48 12 = some ⟨-70369962161911054217778950803897935720,-15369959858054870876648813609430215822⟩ := by decide +kernel
theorem chunk021_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 60 12 = some ⟨-28779948101307562525237524195921868270,-5494271698475194130736076362446191745⟩ := by decide +kernel
theorem chunk021_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 72 12 = some ⟨-8945763785256493501434207368706362081,-1526254445500457550538512967020203894⟩ := by decide +kernel
theorem chunk021_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 84 12 = some ⟨-2182202661198561586030536290277770931,-337481692327246998359418332437229160⟩ := by decide +kernel
theorem chunk021_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 96 12 = some ⟨-429568232545591011228503404076230957,-60596925462821601333302437921881554⟩ := by decide +kernel
theorem chunk021_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 108 12 = some ⟨-69137793227081423519070676127749421,-8934210583856354975774773374671774⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk021_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 96 12 12 chunk021_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 84 12 24 chunk021_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 72 12 36 chunk021_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 60 12 48 chunk021_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 48 12 60 chunk021_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 36 12 72 chunk021_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 24 12 84 chunk021_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 12 12 96 chunk021_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 21 0 12 108 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
