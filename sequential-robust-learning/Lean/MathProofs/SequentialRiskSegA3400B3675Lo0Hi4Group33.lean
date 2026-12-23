import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk066_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 0 12 = some ⟨1010791208065572334286558825365641614,4347198369331850342519113361129569592⟩ := by decide +kernel
theorem chunk066_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 12 12 = some ⟨6420968128030651991988964585924773815,18794985776146316771491305403454535924⟩ := by decide +kernel
theorem chunk066_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 24 12 = some ⟨14054846976302538263924315723846721037,35216592451401422171225869701710263009⟩ := by decide +kernel
theorem chunk066_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 36 12 = some ⟨20340711828522386012787452468850453199,47451903882839913275077325436832368414⟩ := by decide +kernel
theorem chunk066_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 48 12 = some ⟨20952305635905577722539875261978969113,46712270211864937169663466578243476011⟩ := by decide +kernel
theorem chunk066_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 60 12 = some ⟨15544410101908155960621515731076260358,33350898579357550358770102357648789759⟩ := by decide +kernel
theorem chunk066_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 72 12 = some ⟨8620515164097627228215058877634150745,17669013484437880019245510423563936468⟩ := by decide +kernel
theorem chunk066_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 84 12 = some ⟨3778007647569075346484065622456109037,7302886729861492047361012431986812731⟩ := by decide +kernel
theorem chunk066_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 96 12 = some ⟨1371967059413420337776331321657189251,2472825809740766796887818798235182777⟩ := by decide +kernel
theorem chunk066_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 108 12 = some ⟨426339966353017771439319724703607234,713793346414613943935736380427507734⟩ := by decide +kernel
theorem chunk066_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 120 12 = some ⟨108961349179828243931991316505218460,190356568091739744772494539571135532⟩ := by decide +kernel
theorem chunk066_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 132 12 = some ⟨23540688945010618540534797757702733,46978783894295518247468553753460540⟩ := by decide +kernel

theorem row066 : row 66 = some (R 66) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk066_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 120 12 12 chunk066_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 108 12 24 chunk066_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 96 12 36 chunk066_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 84 12 48 chunk066_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 72 12 60 chunk066_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 60 12 72 chunk066_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 48 12 84 chunk066_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 36 12 96 chunk066_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 24 12 108 chunk066_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 12 12 120 chunk066_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 66 0 12 132 chunk066_00 h01
  exact h00
theorem chunk067_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 0 12 = some ⟨894342809544253615547406468343978392,3939292952178522984257528538324427024⟩ := by decide +kernel
theorem chunk067_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 12 12 = some ⟨5726486761292485775725332948096586499,17101379931312673163974600960777762961⟩ := by decide +kernel
theorem chunk067_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 24 12 = some ⟨12715344074418629292992485904397130458,32588400338616304584144797632887150171⟩ := by decide +kernel
theorem chunk067_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 36 12 = some ⟨18734690116599794051098422973302084821,44698061018978241174252313463669998669⟩ := by decide +kernel
theorem chunk067_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 48 12 = some ⟨19571637737615681307502982932331405425,44631898305094600561634976868906568781⟩ := by decide +kernel
theorem chunk067_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 60 12 = some ⟨14627842724217595447092216359202609206,32073621528020339067829355006494593008⟩ := by decide +kernel
theorem chunk067_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 72 12 = some ⟨8131313264290286728244070027613496558,17022769699461091442938519347207574849⟩ := by decide +kernel
theorem chunk067_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 84 12 = some ⟨3558041870599372431982941762070769931,7021813593036193746236810285754733766⟩ := by decide +kernel
theorem chunk067_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 96 12 = some ⟨1286411676912788596990231187065923975,2367643974538732072730461074772731080⟩ := by decide +kernel
theorem chunk067_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 108 12 = some ⟨398401625225413026402294262202604478,678048804099109702834325330084963844⟩ := by decide +kernel
theorem chunk067_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 120 12 = some ⟨102981443004319541073325945344367295,177707395597191805199359018324152889⟩ := by decide +kernel
theorem chunk067_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 132 12 = some ⟨22120779443079018403808416083916283,43580426145932517093563394914099920⟩ := by decide +kernel

theorem row067 : row 67 = some (R 67) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk067_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 120 12 12 chunk067_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 108 12 24 chunk067_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 96 12 36 chunk067_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 84 12 48 chunk067_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 72 12 60 chunk067_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 60 12 72 chunk067_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 48 12 84 chunk067_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 36 12 96 chunk067_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 24 12 108 chunk067_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 12 12 120 chunk067_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 67 0 12 132 chunk067_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
