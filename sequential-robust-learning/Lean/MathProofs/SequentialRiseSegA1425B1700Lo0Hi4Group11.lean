import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 0 12 = some ⟨-26779066580658310181233365281584642427,-4833995927511890836040705240752909904⟩ := by decide +kernel
theorem chunk022_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 12 12 = some ⟨-113262440701880430054613522842793623201,-30247303624485119733683357087979141202⟩ := by decide +kernel
theorem chunk022_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 24 12 = some ⟨-155768930497405577457840897420097436238,-44796210485896837943001172320036617637⟩ := by decide +kernel
theorem chunk022_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 36 12 = some ⟨-130568951938629713000647384984516935996,-33602256050822659475704047430695160023⟩ := by decide +kernel
theorem chunk022_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 48 12 = some ⟨-72485339376887758789432205966371322996,-15939772634823559039808892192594252844⟩ := by decide +kernel
theorem chunk022_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 60 12 = some ⟨-28935398371564846600011617488937112630,-5620463276349828277304562021502168198⟩ := by decide +kernel
theorem chunk022_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 72 12 = some ⟨-8753735838875816709381153023053144956,-1530449955357452700225551287587506570⟩ := by decide +kernel
theorem chunk022_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 84 12 = some ⟨-2081050703396708499848497712391341029,-330502778146671304307232544553453873⟩ := by decide +kernel
theorem chunk022_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 96 12 = some ⟨-397631899716600013229650130410900583,-57744784161527702852895165948533302⟩ := by decide +kernel
theorem chunk022_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 108 12 = some ⟨-62375136189412260826795241834610428,-8288729118459123013489280480556492⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk022_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 96 12 12 chunk022_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 84 12 24 chunk022_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 72 12 36 chunk022_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 60 12 48 chunk022_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 48 12 60 chunk022_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 36 12 72 chunk022_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 24 12 84 chunk022_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 12 12 96 chunk022_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 22 0 12 108 chunk022_00 h01
  exact h00
theorem chunk023_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 0 12 = some ⟨-29576345383868639459806609519559581456,-5094816936993065196239191132341188395⟩ := by decide +kernel
theorem chunk023_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 12 12 = some ⟨-123920029509711782614655521812221484094,-31684289354694531625395022694782616438⟩ := by decide +kernel
theorem chunk023_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 24 12 = some ⟨-166175718834625350910455125203883049086,-46677115887708259057794064184157166661⟩ := by decide +kernel
theorem chunk023_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 36 12 = some ⟨-136113387492374518803073794035025229688,-34920469770305265690304191247092609229⟩ := by decide +kernel
theorem chunk023_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 48 12 = some ⟨-74021301896075795288372105008991497282,-16406371129803229074331577973395052319⟩ := by decide +kernel
theorem chunk023_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 60 12 = some ⟨-28875458598646193210874281190890203477,-5697813827050966622728898884573984639⟩ := by decide +kernel
theorem chunk023_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 72 12 = some ⟨-8517572689652014861383294889414559293,-1521481408077403137799403212542436490⟩ := by decide +kernel
theorem chunk023_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 84 12 = some ⟨-1970624872923731918448016094288844203,-321699713979271219086626909156332459⟩ := by decide +kernel
theorem chunk023_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 96 12 = some ⟨-366196817546486001282322967985083619,-54794904416028152449588551972019486⟩ := by decide +kernel
theorem chunk023_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 108 12 = some ⟨-55854304576230886109890511844217923,-7641627059612357936974482854476913⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk023_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 96 12 12 chunk023_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 84 12 24 chunk023_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 72 12 36 chunk023_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 60 12 48 chunk023_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 48 12 60 chunk023_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 36 12 72 chunk023_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 24 12 84 chunk023_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 12 12 96 chunk023_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 23 0 12 108 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
