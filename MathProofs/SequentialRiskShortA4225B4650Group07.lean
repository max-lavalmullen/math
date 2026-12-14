import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 0 12 = some ⟨28969753949456123454729156902439561940,87303231090938793538117044776986036189⟩ := by decide +kernel
theorem chunk014_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 12 12 = some ⟨51970355085892826898312610779377162479,89262423355424397287816770466345476844⟩ := by decide +kernel
theorem chunk014_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 24 12 = some ⟨8501091650960158914814493885247439990,20167358398169409986995701335151568660⟩ := by decide +kernel
theorem chunk014_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 36 12 = some ⟨310598054996937973148588965995658853,1254289225932835372611909566890516235⟩ := by decide +kernel
theorem chunk014_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 48 12 = some ⟨3110449670166619959960529581077938,21463510214561870996819643761432808⟩ := by decide +kernel
theorem chunk014_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 60 12 = some ⟨9102482704909553260468458981434,104605171338200695326078864276440⟩ := by decide +kernel
theorem chunk014_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 72 12 = some ⟨7813529291073767745887524416,152470278376231625903371291249⟩ := by decide +kernel
theorem chunk014_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 84 12 = some ⟨2039170262525237662978172,65642332092352929219110399⟩ := by decide +kernel
theorem chunk014_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 96 12 = some ⟨159055284662670671502,8650529694197764486963⟩ := by decide +kernel
theorem chunk014_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 108 12 = some ⟨3750389303379226,340279867576129481⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk014_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 96 12 12 chunk014_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 84 12 24 chunk014_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 72 12 36 chunk014_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 60 12 48 chunk014_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 48 12 60 chunk014_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 36 12 72 chunk014_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 24 12 84 chunk014_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 12 12 96 chunk014_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 14 0 12 108 chunk014_00 h01
  exact h00
theorem chunk015_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 0 12 = some ⟨28571459071084484701940345443601635222,87685600948367402357956758042546802696⟩ := by decide +kernel
theorem chunk015_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 12 12 = some ⟨51157302116816007200210374518994252936,89353309429748278176669723171294411952⟩ := by decide +kernel
theorem chunk015_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 24 12 = some ⟨8470914463913663738577686963682147988,20134666492924938973372993526819552718⟩ := by decide +kernel
theorem chunk015_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 36 12 = some ⟨303553407120359635538412092592764842,1249662415692845485365140797460490115⟩ := by decide +kernel
theorem chunk015_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 48 12 = some ⟨3006236721352357998883640874195602,21215887212047954469186466002829825⟩ := by decide +kernel
theorem chunk015_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 60 12 = some ⟨8666173279627086317747410228671,104851503366483870881952825106737⟩ := by decide +kernel
theorem chunk015_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 72 12 = some ⟨7425581810325087228248564003,150161073154889133493212977767⟩ := by decide +kernel
theorem chunk015_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 84 12 = some ⟨1908418631658325470330746,65615028694258660229860045⟩ := by decide +kernel
theorem chunk015_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 96 12 = some ⟨149376638415359080911,8680578835251258594580⟩ := by decide +kernel
theorem chunk015_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 108 12 = some ⟨3533086380645686,340087980887038933⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk015_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 96 12 12 chunk015_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 84 12 24 chunk015_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 72 12 36 chunk015_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 60 12 48 chunk015_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 48 12 60 chunk015_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 36 12 72 chunk015_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 24 12 84 chunk015_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 12 12 96 chunk015_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 15 0 12 108 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
