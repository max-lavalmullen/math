import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 0 12 = some ⟨-201879198479476520719871965823732085352,-8749556668916866212598125151457119414⟩ := by decide +kernel
theorem chunk016_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 12 12 = some ⟨-343639107954847086615909331403434413624,-35517652738290483529162339066016529175⟩ := by decide +kernel
theorem chunk016_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 24 12 = some ⟨-99608450912274268615065656525045502246,-9314847617691205453920947078676274093⟩ := by decide +kernel
theorem chunk016_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 36 12 = some ⟨-6914713859004462602447689738872419891,-397763044233733246156770380595295673⟩ := by decide +kernel
theorem chunk016_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 48 12 = some ⟨-162818245600404145656673714613046969,-5688592516868602238253607062007629⟩ := by decide +kernel
theorem chunk016_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 60 12 = some ⟨-1699196818674750117660886321824474,-36345891920153101710438913206907⟩ := by decide +kernel
theorem chunk016_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 72 12 = some ⟨-8716751299299180170815088816350,-115609460743546101844970327440⟩ := by decide +kernel
theorem chunk016_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 84 12 = some ⟨-22869078114130956724745632708,-188751226877119959435844873⟩ := by decide +kernel
theorem chunk016_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 96 12 = some ⟨-30923038477408550699835463,-160680518836602108947753⟩ := by decide +kernel
theorem chunk016_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 108 12 = some ⟨-21970061890988933824510,-71168571884030054483⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk016_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 96 12 12 chunk016_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 84 12 24 chunk016_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 72 12 36 chunk016_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 60 12 48 chunk016_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 48 12 60 chunk016_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 36 12 72 chunk016_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 24 12 84 chunk016_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 12 12 96 chunk016_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 16 0 12 108 chunk016_00 h01
  exact h00
theorem chunk017_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 0 12 = some ⟨-218988814178693072499432142890321372337,1017871597526074615670059978471961847⟩ := by decide +kernel
theorem chunk017_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 12 12 = some ⟨-363543661106422461743867202422791265813,-26951495407043898043021338500803965474⟩ := by decide +kernel
theorem chunk017_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 24 12 = some ⟨-103221955087753706186262389334522239679,-9812507510244722196001676745764748347⟩ := by decide +kernel
theorem chunk017_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 36 12 = some ⟨-6717682267784297165377317003191523923,-412801783316423030871875794908418124⟩ := by decide +kernel
theorem chunk017_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 48 12 = some ⟨-142763944700720638668959597774405094,-5441419480109756857386917085692836⟩ := by decide +kernel
theorem chunk017_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 60 12 = some ⟨-1325480645050306324583858515225689,-31408316654676844220009114094024⟩ := by decide +kernel
theorem chunk017_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 72 12 = some ⟨-6058361845480850684934249373887,-89570396135176535548530046836⟩ := by decide +kernel
theorem chunk017_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 84 12 = some ⟨-14125176203228937918409238135,-132345613791209578234270003⟩ := by decide +kernel
theorem chunk017_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 96 12 = some ⟨-17084619176719486667873581,-100088158405047682910471⟩ := by decide +kernel
theorem chunk017_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 108 12 = some ⟨-10782782538185073694212,-39484879819361202506⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk017_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 96 12 12 chunk017_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 84 12 24 chunk017_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 72 12 36 chunk017_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 60 12 48 chunk017_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 48 12 60 chunk017_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 36 12 72 chunk017_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 24 12 84 chunk017_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 12 12 96 chunk017_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 17 0 12 108 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
