import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk033_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 0 12 = some ⟨6154785188275765352779894266493271004,18134341814383934431066829798134766473⟩ := by decide +kernel
theorem chunk033_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 12 12 = some ⟨39963153896086409923302485028260364305,79296598907893579944468095891624536088⟩ := by decide +kernel
theorem chunk033_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 24 12 = some ⟨75044849465521608550016430806510400188,119952532038275133373687748563560737463⟩ := by decide +kernel
theorem chunk033_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 36 12 = some ⟨84958276403019897700918991489114624989,118529092320933092934448479769407562594⟩ := by decide +kernel
theorem chunk033_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 48 12 = some ⟨71519105372998978477388520649700242398,91509555532333223351372345887931502842⟩ := by decide +kernel
theorem chunk033_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 60 12 = some ⟨46783180923248011260098241999165246011,60406228487934583217091119935472707035⟩ := by decide +kernel
theorem chunk033_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 72 12 = some ⟨24718749953355771460779053870016277539,34941832005162756891299841388565247901⟩ := by decide +kernel
theorem chunk033_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 84 12 = some ⟨11128154964682186222809907119831535578,17275548936146897922754841935728966121⟩ := by decide +kernel
theorem chunk033_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 96 12 = some ⟨4315602785221945459656824235075279121,7373859772934837293065642729972294752⟩ := by decide +kernel
theorem chunk033_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 108 12 = some ⟨1455659380928649920894487690081128405,2740735511696484095370501048142572289⟩ := by decide +kernel
theorem chunk033_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 120 12 = some ⟨429687970041107263887199459889890426,891649503150109570355835301337092245⟩ := by decide +kernel
theorem chunk033_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 132 12 = some ⟨111806564929112049575281144449715772,254618983165272706338785374960316442⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk033_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 120 12 12 chunk033_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 108 12 24 chunk033_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 96 12 36 chunk033_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 84 12 48 chunk033_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 72 12 60 chunk033_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 60 12 72 chunk033_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 48 12 84 chunk033_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 36 12 96 chunk033_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 24 12 108 chunk033_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 12 12 120 chunk033_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 33 0 12 132 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
