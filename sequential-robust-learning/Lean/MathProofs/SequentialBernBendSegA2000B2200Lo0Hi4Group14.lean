import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 0 12 = some ⟨-181090306540759485292767575754632638650,41724895500840879167783437413382250433⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 12 12 = some ⟨-422344886823382729278630181978641505019,-9119562927230764407935345720601090299⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 24 12 = some ⟨-239708750993613213169653365577695779450,-62940589250060591965383107947005069508⟩ := by decide +kernel
theorem chunk028_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 36 12 = some ⟨-57972807798942963129267320823482460273,-22208112840066143589378235076618349289⟩ := by decide +kernel
theorem chunk028_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 48 12 = some ⟨-6236732455483614416972728418104665320,-1142524858409656453029914791186455336⟩ := by decide +kernel
theorem chunk028_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 60 12 = some ⟨-65827582792782940403237669595438249,423930848206437395219380961470931177⟩ := by decide +kernel
theorem chunk028_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 72 12 = some ⟨9856903029749772538714790855087501,83541400069656432690362420800671157⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk028_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 60 12 12 chunk028_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 48 12 24 chunk028_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 36 12 36 chunk028_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 24 12 48 chunk028_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 12 12 60 chunk028_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 28 0 12 72 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 0 12 = some ⟨-175147458652053897508834535119690617174,67028318968823578399693264156972228967⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 12 12 = some ⟨-406286295644974496900787429898299949836,29948244283022418035040016087792853071⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 24 12 = some ⟨-245675092325982455210232091523223783642,-58845589374635410533158966271709679038⟩ := by decide +kernel
theorem chunk029_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 36 12 = some ⟨-62550801185924422837420503102296541277,-24211584286492660131316977066697406269⟩ := by decide +kernel
theorem chunk029_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 48 12 = some ⟨-7002529411523109601767170228931759173,-1494521398212175560310036926560679898⟩ := by decide +kernel
theorem chunk029_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 60 12 = some ⟨-123119133748107577071809154409754078,341448676290784945286680835610911102⟩ := by decide +kernel
theorem chunk029_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 72 12 = some ⟨8339734771235252298975935450076488,75734634021594217397596297608324833⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk029_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 60 12 12 chunk029_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 48 12 24 chunk029_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 36 12 36 chunk029_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 24 12 48 chunk029_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 12 12 60 chunk029_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 29 0 12 72 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
