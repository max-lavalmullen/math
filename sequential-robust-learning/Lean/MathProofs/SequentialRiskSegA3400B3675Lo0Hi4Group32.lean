import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk064_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 0 12 = some ⟨1271346269679615406073480223839525163,5264250134776896280334234201962177355⟩ := by decide +kernel
theorem chunk064_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 12 12 = some ⟨8000997261280479695459481034105951583,22469823799111786923481554390376304233⟩ := by decide +kernel
theorem chunk064_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 24 12 = some ⟨17017357699878920053825576376009378667,40763471382281614521289436333294244308⟩ := by decide +kernel
theorem chunk064_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 36 12 = some ⟨23785380660774415347703238212040658819,52972667880675228580751921361365222460⟩ := by decide +kernel
theorem chunk064_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 48 12 = some ⟨23874805913900277523666705966092472572,50843614870170018832807674228525238980⟩ := by decide +kernel
theorem chunk064_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 60 12 = some ⟨17483671729015151540361903736415656962,35693481756179990236113067185639403319⟩ := by decide +kernel
theorem chunk064_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 72 12 = some ⟨9686844565303736756587975963846416008,18854288704853035507959513193227857915⟩ := by decide +kernel
theorem chunk064_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 84 12 = some ⟨4258816291581332594393463656589080203,7869176020361710211224074218857116384⟩ := by decide +kernel
theorem chunk064_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 96 12 = some ⟨1558052947965598096519937441837997493,2682000407531368976506327670106983964⟩ := by decide +kernel
theorem chunk064_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 108 12 = some ⟨484901701402046212866309046542641370,786662258375284012000565868823831085⟩ := by decide +kernel
theorem chunk064_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 120 12 = some ⟨122021566140838071103584406602451145,217044644775095523034770849725466788⟩ := by decide +kernel
theorem chunk064_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 132 12 = some ⟨26611360042034060390007646721608831,54102476349682767401197119504616647⟩ := by decide +kernel

theorem row064 : row 64 = some (R 64) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk064_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 120 12 12 chunk064_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 108 12 24 chunk064_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 96 12 36 chunk064_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 84 12 48 chunk064_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 72 12 60 chunk064_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 60 12 72 chunk064_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 48 12 84 chunk064_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 36 12 96 chunk064_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 24 12 108 chunk064_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 12 12 120 chunk064_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 64 0 12 132 chunk064_00 h01
  exact h00
theorem chunk065_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 0 12 = some ⟨1136448110085687418514722549020089738,4785233446271470179603549277631277281⟩ := by decide +kernel
theorem chunk065_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 12 12 = some ⟨7176039272065695640572229695968526243,20596211055368893207750064977730272969⟩ := by decide +kernel
theorem chunk065_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 24 12 = some ⟨15476516896531759289280454130831082698,37926801638527539877507746070027137105⟩ := by decide +kernel
theorem chunk065_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 36 12 = some ⟨22007981331225671106645134006058095331,50238800898870049983740804447267748544⟩ := by decide +kernel
theorem chunk065_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 48 12 = some ⟨22353248425215825112362034608388768391,48777692521314840899365560927159281197⟩ := by decide +kernel
theorem chunk065_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 60 12 = some ⟨16476998807238584397772676007436684255,34546368599279072752454702578550859827⟩ := by decide +kernel
theorem chunk065_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 72 12 = some ⟨9122940220922219947783053988510842214,18301315557786615394427958205477070866⟩ := by decide +kernel
theorem chunk065_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 84 12 = some ⟨4006192368015348179569758059751328048,7578194474808606464552794285043779616⟩ := by decide +kernel
theorem chunk065_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 96 12 = some ⟨1458629841244396284292195733637361762,2579623926971057999723398826233516820⟩ := by decide +kernel
theorem chunk065_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 108 12 = some ⟨454109592834197526777642930796001470,750466175682227569337459547728639693⟩ := by decide +kernel
theorem chunk065_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 120 12 = some ⟨115029678928326718386720811194909821,203435676225457464221171974827813210⟩ := by decide +kernel
theorem chunk065_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 132 12 = some ⟨24942957758036571882800290516643759,50436373435664090808744930946255148⟩ := by decide +kernel

theorem row065 : row 65 = some (R 65) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk065_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 120 12 12 chunk065_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 108 12 24 chunk065_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 96 12 36 chunk065_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 84 12 48 chunk065_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 72 12 60 chunk065_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 60 12 72 chunk065_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 48 12 84 chunk065_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 36 12 96 chunk065_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 24 12 108 chunk065_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 12 12 120 chunk065_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 65 0 12 132 chunk065_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
