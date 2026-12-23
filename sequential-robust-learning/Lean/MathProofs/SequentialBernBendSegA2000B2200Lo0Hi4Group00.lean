import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 0 12 = some ⟨-275133726087553995039074379673,11571934773893183425706170503021665⟩ := by decide +kernel
theorem chunk000_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 12 12 = some ⟨0,57005047054354570947504278882474158⟩ := by decide +kernel
theorem chunk000_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 24 12 = some ⟨0,84290906054523677335976477644167196⟩ := by decide +kernel
theorem chunk000_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 36 12 = some ⟨0,66109599200085669112767640599145801⟩ := by decide +kernel
theorem chunk000_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 48 12 = some ⟨0,32182978006682932563381393818178546⟩ := by decide +kernel
theorem chunk000_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 60 12 = some ⟨0,10341822163007134755055885660895614⟩ := by decide +kernel
theorem chunk000_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 72 12 = some ⟨0,2266713321098807579650276182132338⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk000_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 60 12 12 chunk000_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 48 12 24 chunk000_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 36 12 36 chunk000_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 24 12 48 chunk000_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 12 12 60 chunk000_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 0 0 12 72 chunk000_00 h01
  exact h00
theorem chunk001_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 0 12 = some ⟨7718109984598704587798065423155024,92308260461270882698358459978007828⟩ := by decide +kernel
theorem chunk001_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 12 12 = some ⟨39979127813792552624133612671052104,453289640964722781692599004274094207⟩ := by decide +kernel
theorem chunk001_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 24 12 = some ⟨54259673766586861779154345523544812,667248002760214585590943381411769088⟩ := by decide +kernel
theorem chunk001_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 36 12 = some ⟨37249069227571753935523030719809220,520115436293497306573279581811051109⟩ := by decide +kernel
theorem chunk001_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 48 12 = some ⟨15311961527524916862171182518221663,252389346370969010004174243797621709⟩ := by decide +kernel
theorem chunk001_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 60 12 = some ⟨4059984008980344753794269725687852,80588587455817946080798067304504789⟩ := by decide +kernel
theorem chunk001_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 72 12 = some ⟨717592393866434676165277193952820,17535252536195486039175799912223622⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk001_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 60 12 12 chunk001_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 48 12 24 chunk001_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 36 12 36 chunk001_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 24 12 48 chunk001_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 12 12 60 chunk001_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 1 0 12 72 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
