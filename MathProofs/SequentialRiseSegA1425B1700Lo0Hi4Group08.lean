import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 0 12 = some ⟨-12075877262728047486229484118885102794,-1961038672520443587241319460417566323⟩ := by decide +kernel
theorem chunk016_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 12 12 = some ⟨-55048503806113327166082697879194235376,-14426841327412996009623168051727142172⟩ := by decide +kernel
theorem chunk016_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 24 12 = some ⟨-88464904560081871690159093330636118942,-23503430276811997423678949608796911703⟩ := by decide +kernel
theorem chunk016_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 36 12 = some ⟨-84717469531975657526709904010719548039,-19978762111076717486400419342467271640⟩ := by decide +kernel
theorem chunk016_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 48 12 = some ⟨-54778510232101514741525091509177245841,-10963625336408438632001904310061550404⟩ := by decide +kernel
theorem chunk016_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 60 12 = some ⟨-25882579489156930243127221603377877869,-4458306504108981070308990797942267359⟩ := by decide +kernel
theorem chunk016_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 72 12 = some ⟨-9341364411954362490393825208399156293,-1411390708534269127892484228416915575⟩ := by decide +kernel
theorem chunk016_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 84 12 = some ⟨-2661228193317608242299041373999687170,-356664435976086226874257877058450204⟩ := by decide +kernel
theorem chunk016_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 96 12 = some ⟨-611077226287929184201763610424796622,-73061971524170495815382115266393884⟩ := by decide +kernel
theorem chunk016_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 108 12 = some ⟨-114464829031815479156544866505593050,-12447491798703308187477379406396503⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk016_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 96 12 12 chunk016_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 84 12 24 chunk016_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 72 12 36 chunk016_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 60 12 48 chunk016_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 48 12 60 chunk016_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 36 12 72 chunk016_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 24 12 84 chunk016_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 12 12 96 chunk016_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 16 0 12 108 chunk016_00 h01
  exact h00
theorem chunk017_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 0 12 = some ⟨-14135263568568361205618058015970727663,-2478046151980752903441258220004493166⟩ := by decide +kernel
theorem chunk017_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 12 12 = some ⟨-63517046428206069675618618148706102517,-17201132513101423156034660303401473858⟩ := by decide +kernel
theorem chunk017_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 24 12 = some ⟨-99677824912185740297168576758232267581,-27325194863899612800189253478367654258⟩ := by decide +kernel
theorem chunk017_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 36 12 = some ⟨-93217095018292829974171932766871977983,-22584934337403157527458079470591120859⟩ := by decide +kernel
theorem chunk017_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 48 12 = some ⟨-58537990150378928156256508837874143600,-12036122761379431956270208274835141882⟩ := by decide +kernel
theorem chunk017_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 60 12 = some ⟨-26764851207512043173492816148671757115,-4742664375799296673298738761699434828⟩ := by decide +kernel
theorem chunk017_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 72 12 = some ⟨-9358514026800165363635811853610263955,-1452392127952873990845788716596475437⟩ := by decide +kernel
theorem chunk017_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 84 12 = some ⟨-2580706240357928224810397905038071685,-358094052892235564914756145136800004⟩ := by decide +kernel
theorem chunk017_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 96 12 = some ⟨-573793339552645541520236146186234724,-71547027610245666688709405169961522⟩ := by decide +kernel
theorem chunk017_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 108 12 = some ⟨-103713916575257778769466458732022460,-11789890569665798725878323984281396⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk017_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 96 12 12 chunk017_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 84 12 24 chunk017_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 72 12 36 chunk017_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 60 12 48 chunk017_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 48 12 60 chunk017_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 36 12 72 chunk017_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 24 12 84 chunk017_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 12 12 96 chunk017_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 17 0 12 108 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
