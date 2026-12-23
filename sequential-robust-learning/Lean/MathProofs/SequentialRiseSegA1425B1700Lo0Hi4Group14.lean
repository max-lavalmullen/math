import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 0 12 = some ⟨-41928402400254371644178401418385463577,-4383267864603169089738317585261527921⟩ := by decide +kernel
theorem chunk028_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 12 12 = some ⟨-167044184325286768183132242398041505776,-27831898118393820864209211881527212215⟩ := by decide +kernel
theorem chunk028_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 24 12 = some ⟨-203903310426532766307089596891031772399,-41717167018186103812741841703082958950⟩ := by decide +kernel
theorem chunk028_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 36 12 = some ⟨-152037200667981402362924072355758836834,-35444101209706425384792975691731055846⟩ := by decide +kernel
theorem chunk028_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 48 12 = some ⟨-77846318588999972248390254950094682757,-17523603286091795021079210951575464399⟩ := by decide +kernel
theorem chunk028_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 60 12 = some ⟨-28015089672776842918619003731183279868,-5966365149221829304154948506691276694⟩ := by decide +kernel
theorem chunk028_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 72 12 = some ⟨-7471359756152839074599384800106114972,-1487192486735396024068633533184649929⟩ := by decide +kernel
theorem chunk028_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 84 12 = some ⟨-1536002816936679546130614552100643649,-281987775368599415624867057613254128⟩ := by decide +kernel
theorem chunk028_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 96 12 = some ⟨-252862363610021837422206044566841552,-42329184267739214338697567553103591⟩ := by decide +kernel
theorem chunk028_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 108 12 = some ⟨-34012522801137084849026560117762582,-5156894003430617084934662981197367⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk028_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 96 12 12 chunk028_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 84 12 24 chunk028_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 72 12 36 chunk028_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 60 12 48 chunk028_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 48 12 60 chunk028_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 36 12 72 chunk028_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 24 12 84 chunk028_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 12 12 96 chunk028_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 28 0 12 108 chunk028_00 h01
  exact h00
theorem chunk029_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 0 12 = some ⟨-43745296870977956093709911401476374780,-3491998924459121890990568675618998036⟩ := by decide +kernel
theorem chunk029_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 12 12 = some ⟨-172504421090381663441093630142225716863,-23257702679664951918985613395420691579⟩ := by decide +kernel
theorem chunk029_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 24 12 = some ⟨-207710420544978130719181086021213364204,-36426194311457343457963561748456857283⟩ := by decide +kernel
theorem chunk029_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 36 12 = some ⟨-152575962413954392712820680682583707705,-33723353736809096780420176573495633176⟩ := by decide +kernel
theorem chunk029_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 48 12 = some ⟨-78009831404014315501399272965976658411,-17412394926383322844026868496706414338⟩ := by decide +kernel
theorem chunk029_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 60 12 = some ⟨-27772718173762740484989869295536315385,-5980868603644948553422314249999330538⟩ := by decide +kernel
theorem chunk029_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 72 12 = some ⟨-7290740844110623527350343155446754107,-1473444179761623664695560023158854518⟩ := by decide +kernel
theorem chunk029_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 84 12 = some ⟨-1468051607693357482743894848736217176,-274056280261240586602750452280305048⟩ := by decide +kernel
theorem chunk029_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 96 12 = some ⟨-236228930260909399312183164153333654,-40126609597930386087932398512206420⟩ := by decide +kernel
theorem chunk029_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 108 12 = some ⟨-31020001871185881764503601148505578,-4759417484422065808114570066876863⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk029_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 96 12 12 chunk029_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 84 12 24 chunk029_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 72 12 36 chunk029_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 60 12 48 chunk029_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 48 12 60 chunk029_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 36 12 72 chunk029_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 24 12 84 chunk029_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 12 12 96 chunk029_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 29 0 12 108 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
