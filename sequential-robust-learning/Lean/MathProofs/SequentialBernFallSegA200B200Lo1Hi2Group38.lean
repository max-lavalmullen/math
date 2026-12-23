import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk076_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 76 0 12 = some ⟨-302556301959462955352710833359724162372,-236243556721402620879156740318884351372⟩ := by decide +kernel
theorem chunk076_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 76 12 12 = some ⟨-349349693594339388019693260936104735697,-280089676646631996898183639279021165539⟩ := by decide +kernel
theorem chunk076_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 76 24 12 = some ⟨-339807756889061701995734266170662070650,-278488708681938556260236340496584121751⟩ := by decide +kernel
theorem chunk076_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 76 36 12 = some ⟨-284868649201415629190976440059453293519,-236694256601919701250591352701002057727⟩ := by decide +kernel

theorem row076 : row 76 = some (R 76) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk076_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 76 24 12 12 chunk076_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 76 12 12 24 chunk076_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 76 0 12 36 chunk076_00 h01
  exact h00
theorem chunk077_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 77 0 12 = some ⟨-304599405507993039332409739731727485062,-234624399936715375742600401772739396553⟩ := by decide +kernel
theorem chunk077_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 77 12 12 = some ⟨-353184293017881792897018429975691494546,-282479207704611240738018103512447719970⟩ := by decide +kernel
theorem chunk077_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 77 24 12 = some ⟨-345083606564341003553852561269486604585,-282085037569296920213862169284651854007⟩ := by decide +kernel
theorem chunk077_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 77 36 12 = some ⟨-289999980607393360860799702822911556959,-240569620225960525540762863191295777427⟩ := by decide +kernel

theorem row077 : row 77 = some (R 77) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk077_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 77 24 12 12 chunk077_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 77 12 12 24 chunk077_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 77 0 12 36 chunk077_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
