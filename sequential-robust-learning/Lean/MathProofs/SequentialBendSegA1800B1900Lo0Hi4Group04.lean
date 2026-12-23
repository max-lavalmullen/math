import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 0 12 = some ⟨1081986116657486507024927939332253577,8590776517217626439616148006349291038⟩ := by decide +kernel
theorem chunk008_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 12 12 = some ⟨5705361900191715807599720846161010259,30900796085159713122173065156408010827⟩ := by decide +kernel
theorem chunk008_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 24 12 = some ⟨1269827340125628417357798295198542325,30515926630124367846392005454312075046⟩ := by decide +kernel
theorem chunk008_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 36 12 = some ⟨-3267490660075513248862831627152438888,12620239642458933401811338205464588306⟩ := by decide +kernel
theorem chunk008_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 48 12 = some ⟨-1312549583584534369080245871865249792,2797771198628726570285283564283753547⟩ := by decide +kernel
theorem chunk008_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 8 60 12 = some ⟨-195787431420423007132995894355767760,373677215748155692671616821196063641⟩ := by decide +kernel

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
theorem chunk009_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 0 12 = some ⟨509007765032974936271319201841923598,10911414712656974218583187812504691474⟩ := by decide +kernel
theorem chunk009_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 12 12 = some ⟨4385383725960261346788367213765197278,36350808524127110993654368984594314048⟩ := by decide +kernel
theorem chunk009_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 24 12 = some ⟨-2261402205457146495127632764072327511,33537987903095393868787594139186011760⟩ := by decide +kernel
theorem chunk009_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 36 12 = some ⟨-5414937458804018767359695061927031287,13099398192247959252795385699430106697⟩ := by decide +kernel
theorem chunk009_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 48 12 = some ⟨-1599929408260982943522871722852138600,2942431914825365632998844273098328668⟩ := by decide +kernel
theorem chunk009_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 9 60 12 = some ⟨-200136301823615844861693203275185258,372892241417720494080887321072847034⟩ := by decide +kernel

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

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
