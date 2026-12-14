import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 0 12 = some ⟨-161439909765188047303644875861058410045,-312095132310711992968052045475001718⟩ := by decide +kernel
theorem chunk022_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 12 12 = some ⟨-318840071020939156715109375884421265268,-82137560413707564226484068475578447696⟩ := by decide +kernel
theorem chunk022_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 24 12 = some ⟨-110867029990149265260264754520603166141,-27374704508580912049615096276153692958⟩ := by decide +kernel
theorem chunk022_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 36 12 = some ⟨-12662132519139847188861575716526667928,1690585248857257954668916779184838758⟩ := by decide +kernel
theorem chunk022_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 48 12 = some ⟨-271676560216848398684730649706452056,1369485091730187223179388401205925954⟩ := by decide +kernel
theorem chunk022_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 60 12 = some ⟨15248966178044494606931578420896769,153726276116869182575453696998431998⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk022_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 48 12 12 chunk022_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 36 12 24 chunk022_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 24 12 36 chunk022_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 12 12 48 chunk022_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 0 12 60 chunk022_00 h01
  exact h00
theorem chunk023_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 0 12 = some ⟨-185443689431106374395246025892465345634,-154795876941026898869481466185079840⟩ := by decide +kernel
theorem chunk023_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 12 12 = some ⟨-353408805423873998461531590797693273979,-92370325685458741444629035815687766652⟩ := by decide +kernel
theorem chunk023_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 24 12 = some ⟨-118488928513486084525154240831479800097,-34025936095705077594688096090270165075⟩ := by decide +kernel
theorem chunk023_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 36 12 = some ⟨-13061626663508466169512230576769476954,643703754580569151336870635629770304⟩ := by decide +kernel
theorem chunk023_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 48 12 = some ⟨-218563392865411285126864678469330031,1244659049930833539215256137811182461⟩ := by decide +kernel
theorem chunk023_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 60 12 = some ⟨16003395810802067324185827125602094,142620918201496132511023942301452510⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk023_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 48 12 12 chunk023_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 36 12 24 chunk023_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 24 12 36 chunk023_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 12 12 48 chunk023_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 0 12 60 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
