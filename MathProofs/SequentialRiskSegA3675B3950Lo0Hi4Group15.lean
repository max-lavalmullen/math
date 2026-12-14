import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 0 12 = some ⟨17241937124291373324435731974025376116,48783015711134066802602137150699176570⟩ := by decide +kernel
theorem chunk030_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 12 12 = some ⟨62807673864394508798123984812937747888,111613147475020252919977156015792328445⟩ := by decide +kernel
theorem chunk030_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 24 12 = some ⟨50139522337370178820617110173480549263,75597127591465624297016205198470949114⟩ := by decide +kernel
theorem chunk030_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 36 12 = some ⟨17265990423741675513370066260864784747,26419925737916594091973727024987688097⟩ := by decide +kernel
theorem chunk030_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 48 12 = some ⟨2812501435667337471020343027969105812,5563972226821118282613005404961957243⟩ := by decide +kernel
theorem chunk030_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 60 12 = some ⟨264629894470733308679278181765789063,673906681660119633462989457117206397⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk030_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 48 12 12 chunk030_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 36 12 24 chunk030_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 24 12 36 chunk030_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 12 12 48 chunk030_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 30 0 12 60 chunk030_00 h01
  exact h00
theorem chunk031_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 0 12 = some ⟨16576648138572990610823020504589355642,47092125847731503021807202219190910385⟩ := by decide +kernel
theorem chunk031_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 12 12 = some ⟨59994430549674204500668955981674115766,108407843306039913876372757671057720216⟩ := by decide +kernel
theorem chunk031_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 24 12 = some ⟨48058374420018631324509911967401598855,74433284053872765008506921902454960485⟩ := by decide +kernel
theorem chunk031_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 36 12 = some ⟨16774154314887231853515448555114824220,25739380990258051376049758469174413744⟩ := by decide +kernel
theorem chunk031_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 48 12 = some ⟨2728544572783403143118475808220963234,5372504159178983238534607911103330809⟩ := by decide +kernel
theorem chunk031_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 60 12 = some ⟨253232923380772221372872412608935581,645085602474651243180183411606211748⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk031_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 48 12 12 chunk031_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 36 12 24 chunk031_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 24 12 36 chunk031_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 12 12 48 chunk031_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 31 0 12 60 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
