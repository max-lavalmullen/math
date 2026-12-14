import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 0 12 = some ⟨3054993992133476852329644236902604770,32653075964504591000278164652959792472⟩ := by decide +kernel
theorem chunk020_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 12 12 = some ⟨4752134830171416079092624796745635188,27041496266076727524821632735025886148⟩ := by decide +kernel
theorem chunk020_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 24 12 = some ⟨367524930718563239191247782104744390,1316582788410755027365757178093348769⟩ := by decide +kernel
theorem chunk020_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 36 12 = some ⟨973586651913657552102333892374569,12232270782142271049881915589939284⟩ := by decide +kernel
theorem chunk020_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 48 12 = some ⟨256713995255442572719247778070,13493253588235308794524925983847⟩ := by decide +kernel
theorem chunk020_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 60 12 = some ⟨7528434285288672768122569,1612133379659423227195274678⟩ := by decide +kernel
theorem chunk020_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 72 12 = some ⟨24268791934837451551,21847897800270711609812⟩ := by decide +kernel
theorem chunk020_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 84 12 = some ⟨8235136998492,31430236463417063⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk020_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 72 12 12 chunk020_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 60 12 24 chunk020_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 48 12 36 chunk020_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 36 12 48 chunk020_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 24 12 60 chunk020_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 12 12 72 chunk020_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 20 0 12 84 chunk020_00 h01
  exact h00
theorem chunk021_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 0 12 = some ⟨2041434494274172280824413340326624670,26191729312207681876837392932464233500⟩ := by decide +kernel
theorem chunk021_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 12 12 = some ⟨3400952049538788233292577433032738061,23606866794521868232793790999370291608⟩ := by decide +kernel
theorem chunk021_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 24 12 = some ⟨284747275940428226798212909862907835,1109311679548490130849964515992133022⟩ := by decide +kernel
theorem chunk021_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 36 12 = some ⟨819862110167670179646219732751410,9999806927414689569138376908406011⟩ := by decide +kernel
theorem chunk021_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 48 12 = some ⟨219752447418894116522962775556,11350913654518431223412952071661⟩ := by decide +kernel
theorem chunk021_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 60 12 = some ⟨6494488118916978522951240,1445396075584199179063888396⟩ := by decide +kernel
theorem chunk021_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 72 12 = some ⟨20912835485036304742,20449790825269634894587⟩ := by decide +kernel
theorem chunk021_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 84 12 = some ⟨7265385668945,30674796818500275⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk021_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 72 12 12 chunk021_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 60 12 24 chunk021_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 48 12 36 chunk021_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 36 12 48 chunk021_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 24 12 60 chunk021_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 12 12 72 chunk021_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 21 0 12 84 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
