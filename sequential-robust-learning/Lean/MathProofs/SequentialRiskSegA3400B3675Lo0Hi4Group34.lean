import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk068_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 0 12 = some ⟨792389268563134252451144143412118129,3551955169107506716766474556486610619⟩ := by decide +kernel
theorem chunk068_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 12 12 = some ⟨5090750459357188113132670696563150387,15549028084704186561318683293571599833⟩ := by decide +kernel
theorem chunk068_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 24 12 = some ⟨11489884188849957474028763504863336636,30140981067864380161074508871903469358⟩ := by decide +kernel
theorem chunk068_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 36 12 = some ⟨17267975325746057900661765273786829242,42107348617238934869902781493878540446⟩ := by decide +kernel
theorem chunk068_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 48 12 = some ⟨18306733945427480390058038901554986082,42680115725463602279861084245392406877⟩ := by decide +kernel
theorem chunk068_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 60 12 = some ⟨13810354591073291557661815977216220038,30997382010765813283602393893186505154⟩ := by decide +kernel
theorem chunk068_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 72 12 = some ⟨7697076159199655867949699560786675499,16488232331982824441333742347498607613⟩ := by decide +kernel
theorem chunk068_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 84 12 = some ⟨3362555168131181237642237410731659106,6779316590465156986113179428663059919⟩ := by decide +kernel
theorem chunk068_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 96 12 = some ⟨1212780789106658459652753810427207139,2272567078250611345606429199056223253⟩ := by decide +kernel
theorem chunk068_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 108 12 = some ⟨374113635277801743505600874404364652,648116557644510898549552726388182604⟩ := by decide +kernel
theorem chunk068_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 120 12 = some ⟨97697598592749349767842532228504689,167024739710198322725265001901640596⟩ := by decide +kernel
theorem chunk068_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 132 12 = some ⟨20888509029157098131132259878945321,40672169629441666887525458679328606⟩ := by decide +kernel

theorem row068 : row 68 = some (R 68) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk068_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 120 12 12 chunk068_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 108 12 24 chunk068_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 96 12 36 chunk068_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 84 12 48 chunk068_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 72 12 60 chunk068_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 60 12 72 chunk068_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 48 12 84 chunk068_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 36 12 96 chunk068_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 24 12 108 chunk068_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 12 12 120 chunk068_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 68 0 12 132 chunk068_00 h01
  exact h00
theorem chunk069_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 0 12 = some ⟨696719400637419644657190414434026627,3189699594016644054693986829391850325⟩ := by decide +kernel
theorem chunk069_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 12 12 = some ⟨4506980393652208612915119320899849589,14068643639682458185102425639877212484⟩ := by decide +kernel
theorem chunk069_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 24 12 = some ⟨10329408405863804191587336559574190714,27723753639486126684185523776458532346⟩ := by decide +kernel
theorem chunk069_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 36 12 = some ⟨15798882149598461670491806367750084957,39457088226796467235629887730325895404⟩ := by decide +kernel
theorem chunk069_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 48 12 = some ⟨17013586867407987443530515912644176794,40603387381116550198698904902042365183⟩ := by decide +kernel
theorem chunk069_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 60 12 = some ⟨12917511015725890370875993379143998384,29652814803777883032260276051617595744⟩ := by decide +kernel
theorem chunk069_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 72 12 = some ⟨7213997066181059486466162354438749209,15806733279141298762535922479476154468⟩ := by decide +kernel
theorem chunk069_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 84 12 = some ⟨3144783812846506724518931317196331967,6484545143203232177308817243922364447⟩ := by decide +kernel
theorem chunk069_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 96 12 = some ⟨1130481095235827934450465146954449776,2167388682289025279492662948055808919⟩ := by decide +kernel
theorem chunk069_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 108 12 = some ⟨347219284051969202654058031894275509,614387899369776539561217682815068078⟩ := by decide +kernel
theorem chunk069_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 120 12 = some ⟨91412587217428059190361692398850018,155342114909158672049880632888330847⟩ := by decide +kernel
theorem chunk069_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 132 12 = some ⟨19559553146053499734992201761602087,37524940313994124460053961627362791⟩ := by decide +kernel

theorem row069 : row 69 = some (R 69) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk069_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 120 12 12 chunk069_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 108 12 24 chunk069_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 96 12 36 chunk069_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 84 12 48 chunk069_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 72 12 60 chunk069_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 60 12 72 chunk069_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 48 12 84 chunk069_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 36 12 96 chunk069_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 24 12 108 chunk069_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 12 12 120 chunk069_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 69 0 12 132 chunk069_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
