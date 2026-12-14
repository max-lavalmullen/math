import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 0 12 = some ⟨-112124365097462313533892761279414543102,7453917555634122134895419957923520056⟩ := by decide +kernel
theorem chunk020_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 12 12 = some ⟨-244392704852463308948945452817584616045,-49425051999751534642706033423278652182⟩ := by decide +kernel
theorem chunk020_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 24 12 = some ⟨-101480187664753654411937195687991456810,-8759129128575386923569157422591875096⟩ := by decide +kernel
theorem chunk020_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 36 12 = some ⟨-13869804473259838605388444190497124100,5726804034991177518121117879800605438⟩ := by decide +kernel
theorem chunk020_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 48 12 = some ⟨-644839708416091547942680382491632139,1736013842515685496200867059265687930⟩ := by decide +kernel
theorem chunk020_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 20 60 12 = some ⟨1416010691389219093148261749242671,171867921234682239254849719094895086⟩ := by decide +kernel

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
theorem chunk021_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 0 12 = some ⟨-135156736312896977684754957791164882034,3767582438227378725855560990897560960⟩ := by decide +kernel
theorem chunk021_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 12 12 = some ⟨-285709203669319317329187275778454731452,-65926847890805665967246164892364903430⟩ := by decide +kernel
theorem chunk021_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 24 12 = some ⟨-110183029100261086528194205619102681392,-15616585578837997836951615790480567625⟩ := by decide +kernel
theorem chunk021_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 36 12 = some ⟨-13832830294072046740570946453253638557,4487478838468815944392393864694269073⟩ := by decide +kernel
theorem chunk021_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 48 12 = some ⟨-524670870222170963463410056041180419,1614257425156854766446888425726399215⟩ := by decide +kernel
theorem chunk021_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 21 60 12 = some ⟨5933926698828291955665564651492000,159623921346352105429452376160464013⟩ := by decide +kernel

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

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
