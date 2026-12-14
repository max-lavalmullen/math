import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 0 12 = some ⟨555615947643427220945001197536126129,8237444484306857443231811360591166882⟩ := by decide +kernel
theorem chunk008_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 12 12 = some ⟨3955510876357584196957955731144910435,28758956474759884429078037770972829017⟩ := by decide +kernel
theorem chunk008_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 24 12 = some ⟨-777765415235895070849297515139139369,27800005389580244412354621493717958059⟩ := by decide +kernel
theorem chunk008_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 36 12 = some ⟨-4176452351315999498047678732766668239,11424425148540014364784453675029879584⟩ := by decide +kernel
theorem chunk008_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 48 12 = some ⟨-1383017172721034658341268666708079568,2670078086322542003758394511063160805⟩ := by decide +kernel
theorem chunk008_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 60 12 = some ⟨-189257270992677905666193657126966445,360284845760713907903680843666710744⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk008_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 48 12 12 chunk008_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 36 12 24 chunk008_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 24 12 36 chunk008_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 12 12 48 chunk008_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 0 12 60 chunk008_00 h01
  exact h00
theorem chunk009_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 0 12 = some ⟨-273790288699852989845072749969591035,10362479750108249039088375531012540770⟩ := by decide +kernel
theorem chunk009_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 12 12 = some ⟨1933884313967027470356385360550296570,33001462049133842251478030413401089049⟩ := by decide +kernel
theorem chunk009_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 24 12 = some ⟨-5270486161702028718931781991989043665,29605428460888548191586969421611922774⟩ := by decide +kernel
theorem chunk009_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 36 12 = some ⟨-6180156894237201098274390293306910458,11940458598592579975135582868107268934⟩ := by decide +kernel
theorem chunk009_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 48 12 = some ⟨-1605758727190470216726894228682502792,2789859482813955110101404651088303382⟩ := by decide +kernel
theorem chunk009_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 60 12 = some ⟨-185194060512266690123298624759450728,359909015306893419606127215924202120⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk009_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 48 12 12 chunk009_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 36 12 24 chunk009_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 24 12 36 chunk009_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 12 12 48 chunk009_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 0 12 60 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
