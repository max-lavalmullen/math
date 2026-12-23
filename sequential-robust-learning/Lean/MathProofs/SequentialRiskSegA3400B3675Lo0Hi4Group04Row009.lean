import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk009_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 0 12 = some ⟨357086816993201114898767844532375930,1417799384737983292442257584142779580⟩ := by decide +kernel
theorem chunk009_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 12 12 = some ⟨2635463426932835210903893290538436574,7352620984356923906536985762087830876⟩ := by decide +kernel
theorem chunk009_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 24 12 = some ⟨5764105882855193366866631809863648924,14936127992017991750362453788258880262⟩ := by decide +kernel
theorem chunk009_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 36 12 = some ⟨7792656179519509848754654083631776247,19471019582327090133987294690289822666⟩ := by decide +kernel
theorem chunk009_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 48 12 = some ⟨7912490686983307592090565571157511530,19036401635214115077338791139278603643⟩ := by decide +kernel
theorem chunk009_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 60 12 = some ⟨6315121505195156063626438050878851000,15046197964524314031067794032752994115⟩ := by decide +kernel
theorem chunk009_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 72 12 = some ⟨4182545734085704768473683154973793115,9834565922498880696992545697742288047⟩ := by decide +kernel
theorem chunk009_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 84 12 = some ⟨2350364038221078380315060033484173164,5497526954179809873183792651422924091⟩ := by decide +kernel
theorem chunk009_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 96 12 = some ⟨1134111657092012971490432048049743466,2641018958669182538253603208518207680⟩ := by decide +kernel
theorem chunk009_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 108 12 = some ⟨471683532399404056711101401632635421,1106814682315599238451076333504960875⟩ := by decide +kernel
theorem chunk009_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 120 12 = some ⟨171099018890840889812995752585393233,408428894917807339108525279374006746⟩ := by decide +kernel
theorem chunk009_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 132 12 = some ⟨54494703408431796750229634031877568,132136281925440916500037124413459717⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk009_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 120 12 12 chunk009_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 108 12 24 chunk009_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 96 12 36 chunk009_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 84 12 48 chunk009_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 72 12 60 chunk009_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 60 12 72 chunk009_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 48 12 84 chunk009_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 36 12 96 chunk009_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 24 12 108 chunk009_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 12 12 120 chunk009_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 9 0 12 132 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
