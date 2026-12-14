import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 0 12 = some ⟨-16449836381596938391443177667682799233,-2947307183220144586164518733354616739⟩ := by decide +kernel
theorem chunk018_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 12 12 = some ⟨-72880839707661440582243386891357862136,-19868342329963051677496305968490993515⟩ := by decide +kernel
theorem chunk018_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 24 12 = some ⟨-111327788146352266994528315399559390092,-31101642002168547298346184413501159951⟩ := by decide +kernel
theorem chunk018_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 36 12 = some ⟨-101625081784671443510533130431266238119,-25036024466625036573294841463159962023⟩ := by decide +kernel
theorem chunk018_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 48 12 = some ⟨-62219206055232057992805862855835640632,-12947227618467943642596254368935737198⟩ := by decide +kernel
theorem chunk018_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 60 12 = some ⟨-27617897411505450899334008399094455162,-4969777285259359439945865522348860655⟩ := by decide +kernel
theorem chunk018_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 72 12 = some ⟨-9360582037002363900587271776102733512,-1477449842844726571471114661004172185⟩ := by decide +kernel
theorem chunk018_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 84 12 = some ⟨-2494530726205537572054248472588619313,-353411553043718963248915233698063781⟩ := by decide +kernel
theorem chunk018_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 96 12 = some ⟨-536270248856575817878403258248536725,-68742776227804812578512705747613040⟩ := by decide +kernel
theorem chunk018_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 108 12 = some ⟨-94673604976007132643184873528174932,-10988692755104620006724406338784832⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk018_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 96 12 12 chunk018_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 84 12 24 chunk018_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 72 12 36 chunk018_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 60 12 48 chunk018_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 48 12 60 chunk018_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 36 12 72 chunk018_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 24 12 84 chunk018_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 12 12 96 chunk018_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 18 0 12 108 chunk018_00 h01
  exact h00
theorem chunk019_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 0 12 = some ⟨-18905208467486506165836797626798863715,-3412231700110757646654523602711397359⟩ := by decide +kernel
theorem chunk019_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 12 12 = some ⟨-82394829812019797310537670960403322977,-22781426576366539309124403674418816930⟩ := by decide +kernel
theorem chunk019_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 24 12 = some ⟨-122855378060928756613272962575793238754,-34961188706632734222871197970248230200⟩ := by decide +kernel
theorem chunk019_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 36 12 = some ⟨-109634605898462259722791524431977070895,-27521021471112212379689370145287690710⟩ := by decide +kernel
theorem chunk019_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 48 12 = some ⟨-65264159957580173437986502259100905093,-13879969159923437039080409575946013290⟩ := by decide +kernel
theorem chunk019_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 60 12 = some ⟨-28169186744195693567194895661493602872,-5182707260790629541424132495904298759⟩ := by decide +kernel
theorem chunk019_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 72 12 = some ⟨-9253346988194017795235675144882473195,-1507713051873323028987995569215354016⟩ := by decide +kernel
theorem chunk019_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 84 12 = some ⟨-2398362113803584864502817099849697911,-350644719687417972484432270619818663⟩ := by decide +kernel
theorem chunk019_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 96 12 = some ⟨-498530356340108488793989730913222819,-66385245770541580812120552438297414⟩ := by decide +kernel
theorem chunk019_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 108 12 = some ⟨-85439920704644181540540264205993740,-10343024289772162989286032260016559⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk019_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 96 12 12 chunk019_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 84 12 24 chunk019_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 72 12 36 chunk019_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 60 12 48 chunk019_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 48 12 60 chunk019_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 36 12 72 chunk019_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 24 12 84 chunk019_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 12 12 96 chunk019_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 19 0 12 108 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
