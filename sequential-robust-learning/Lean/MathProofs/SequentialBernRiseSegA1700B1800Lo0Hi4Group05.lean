import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 0 12 = some ⟨-12542548332670557556323699090288830592,-3106317781555322463569545224865830001⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 12 12 = some ⟨-49574101597047134841565309746733983716,-15841743551325324665651366550783802182⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 24 12 = some ⟨-54734460044501938008245384189052238287,-16011100208218745691122306683487207022⟩ := by decide +kernel
theorem chunk010_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 36 12 = some ⟨-28886398489495188584143653453981102158,-7375867907085154515692673756336183964⟩ := by decide +kernel
theorem chunk010_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 48 12 = some ⟨-8776287607399473730788471765972022460,-1943854235151219507286115529414721051⟩ := by decide +kernel
theorem chunk010_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 60 12 = some ⟨-1674296666516896175127522245818626802,-324301883903135086439080628746119278⟩ := by decide +kernel
theorem chunk010_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 72 12 = some ⟨-211067523656340431899222138332063486,-36114937423671306548598588987159887⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk010_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 60 12 12 chunk010_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 48 12 24 chunk010_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 36 12 36 chunk010_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 24 12 48 chunk010_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 12 12 60 chunk010_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 0 12 72 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 0 12 = some ⟨-15612955923308110103032770353039987831,-4188469001365669805597061955493532905⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 12 12 = some ⟨-59940434275533847380562910028632647379,-20301931439825004592499574324502609948⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 24 12 = some ⟨-63321039145836780265916205522434473549,-19484616216529665164316699416237513234⟩ := by decide +kernel
theorem chunk011_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 36 12 = some ⟨-31734927705839976332568384479709368810,-8444361378027108468421063436573555573⟩ := by decide +kernel
theorem chunk011_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 48 12 = some ⟨-9098874309674460252389726756408917925,-2108796326718269614311540324498427094⟩ := by decide +kernel
theorem chunk011_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 60 12 = some ⟨-1643566150262263262561180000698107740,-334033675918437769978056135474358772⟩ := by decide +kernel
theorem chunk011_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 72 12 = some ⟨-196072932850873518509947315567259479,-35237964587752708748101759333006946⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk011_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 60 12 12 chunk011_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 48 12 24 chunk011_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 36 12 36 chunk011_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 24 12 48 chunk011_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 12 12 60 chunk011_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 0 12 72 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
