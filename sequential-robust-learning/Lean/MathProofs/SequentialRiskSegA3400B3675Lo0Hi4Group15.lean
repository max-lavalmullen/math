import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 0 12 = some ⟨5721424205193567892380958986671056413,16756329690530842515511436773305487509⟩ := by decide +kernel
theorem chunk030_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 12 12 = some ⟨37837824699938204034014209987382905135,74909489045323622510982754936702167709⟩ := by decide +kernel
theorem chunk030_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 24 12 = some ⟨72351658471044345121509133955108425165,115757310936172147623879176309550208967⟩ := by decide +kernel
theorem chunk030_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 36 12 = some ⟨83162376080429219177679872429655430478,115500830252376576021666798056710924131⟩ := by decide +kernel
theorem chunk030_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 48 12 = some ⟨70188464746903730583202538603262650944,89818104075285009937947372148872284523⟩ := by decide +kernel
theorem chunk030_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 60 12 = some ⟨45400535072933994056169987419042346124,60745259087102567474070027360365664830⟩ := by decide +kernel
theorem chunk030_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 72 12 = some ⟨24314095418984134638171836995709043579,35199417663077521212961293465323053736⟩ := by decide +kernel
theorem chunk030_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 84 12 = some ⟨11097542581017908387072303258142649526,17510684231054054087572467149162035238⟩ := by decide +kernel
theorem chunk030_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 96 12 = some ⟨4380943457806774541330284095736480043,7561232418488741675340466027769623922⟩ := by decide +kernel
theorem chunk030_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 108 12 = some ⟨1503784299648398674428811828248681497,2843401038913517860277188497137895508⟩ := by decide +kernel
theorem chunk030_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 120 12 = some ⟨452466058621157865868815485176076203,938580932174115786852949477653582792⟩ := by decide +kernel
theorem chunk030_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 132 12 = some ⟨119972499757035102249769513779201074,272473037842357644247694376452545445⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk030_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 120 12 12 chunk030_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 108 12 24 chunk030_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 96 12 36 chunk030_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 84 12 48 chunk030_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 72 12 60 chunk030_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 60 12 72 chunk030_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 48 12 84 chunk030_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 36 12 96 chunk030_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 24 12 108 chunk030_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 12 12 120 chunk030_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 30 0 12 132 chunk030_00 h01
  exact h00
theorem chunk031_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 0 12 = some ⟨5950542198830051297088810621872976375,17244892411588704359350715165370381516⟩ := by decide +kernel
theorem chunk031_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 12 12 = some ⟨38735666247418602029779072159656498932,76524405991833078647450324520076165394⟩ := by decide +kernel
theorem chunk031_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 24 12 = some ⟨73660879609499482598120835604565629032,117426775317248785852339059589118623887⟩ := by decide +kernel
theorem chunk031_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 36 12 = some ⟨84111422551631404614400662938106840981,116625866012521684090475488189477935164⟩ := by decide +kernel
theorem chunk031_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 48 12 = some ⟨70837368902857790582252105472528829028,90351149719551351700203077836071344538⟩ := by decide +kernel
theorem chunk031_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 60 12 = some ⟨45856584302012194643489609381950410956,60682062920464948614819008547823241614⟩ := by decide +kernel
theorem chunk031_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 72 12 = some ⟨24427448150812512520471749423837499962,35108706637159197039336341490433177354⟩ := by decide +kernel
theorem chunk031_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 84 12 = some ⟨11083967036872322181678763564565881509,17431222216486961546868265055461599083⟩ := by decide +kernel
theorem chunk031_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 96 12 = some ⟨4345786897116679895832735088216537640,7503866197568203945267536844787254861⟩ := by decide +kernel
theorem chunk031_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 108 12 = some ⟨1486606569545249425393030027343962834,2809833023911108092916752217576994666⟩ := by decide +kernel
theorem chunk031_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 120 12 = some ⟨445427317134344208215176835283716901,922144081270019780213374688267667678⟩ := by decide +kernel
theorem chunk031_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 132 12 = some ⟨117369187488788127236920791084020452,266324494445140734933967657161715683⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk031_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 120 12 12 chunk031_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 108 12 24 chunk031_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 96 12 36 chunk031_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 84 12 48 chunk031_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 72 12 60 chunk031_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 60 12 72 chunk031_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 48 12 84 chunk031_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 36 12 96 chunk031_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 24 12 108 chunk031_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 12 12 120 chunk031_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 31 0 12 132 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
