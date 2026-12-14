import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 0 12 = some ⟨-116690210979632446358503444735206318767,3604471041883147036877463747713695744⟩ := by decide +kernel
theorem chunk020_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 12 12 = some ⟨-245987773789037179094973028973148823970,-57126674932873714374381729943269413052⟩ := by decide +kernel
theorem chunk020_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 24 12 = some ⟨-96140208130863165115310530696639037444,-14467978897187869943956484823101305715⟩ := by decide +kernel
theorem chunk020_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 36 12 = some ⟨-12383589750197776192650362293225335576,3969207334036549547281565663930512196⟩ := by decide +kernel
theorem chunk020_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 48 12 = some ⟨-432505182429742871749648999014885364,1621769051796981604470248758661892023⟩ := by decide +kernel
theorem chunk020_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 60 12 = some ⟨11482737820941643011709437189439269,178765214749260226751294293380420037⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk020_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 48 12 12 chunk020_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 36 12 24 chunk020_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 24 12 36 chunk020_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 12 12 48 chunk020_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 0 12 60 chunk020_00 h01
  exact h00
theorem chunk021_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 0 12 = some ⟨-138433691095715807875037862729234474109,1157153231891862520850425664560891341⟩ := by decide +kernel
theorem chunk021_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 12 12 = some ⟨-283136874132155668199897626992357197172,-70346643636168971043327671986552291794⟩ := by decide +kernel
theorem chunk021_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 24 12 = some ⟨-103652135438179317769247616082321139024,-20823662591108034283009629557066377693⟩ := by decide +kernel
theorem chunk021_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 36 12 = some ⟨-12453625381685183788850921057063351219,2799526694718366111339610909134122544⟩ := by decide +kernel
theorem chunk021_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 48 12 = some ⟨-342981764566367830912938832231305067,1500851902774149538579137009281570992⟩ := by decide +kernel
theorem chunk021_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 60 12 = some ⟨13838721175577959312081191082585583,166518907726273737254825264224646386⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk021_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 48 12 12 chunk021_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 36 12 24 chunk021_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 24 12 36 chunk021_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 12 12 48 chunk021_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 0 12 60 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
