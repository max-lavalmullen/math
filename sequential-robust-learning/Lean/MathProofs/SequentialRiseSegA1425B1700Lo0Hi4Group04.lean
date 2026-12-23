import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 0 12 = some ⟨-1990371737952558223079884169235293502,-72732463605669350700575408740214240⟩ := by decide +kernel
theorem chunk008_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 12 12 = some ⟨-9969487033392329023712199045617382017,-1249200920361372634145528664967513528⟩ := by decide +kernel
theorem chunk008_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 24 12 = some ⟨-18336294155173143584078456690205590966,-2613912307599789208991301277492989992⟩ := by decide +kernel
theorem chunk008_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 36 12 = some ⟨-20885074467694940505195562609111904418,-2900146037398549589188433024047522719⟩ := by decide +kernel
theorem chunk008_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 48 12 = some ⟨-16817732267001171025844647677100952927,-2163042285086162926483044993548985073⟩ := by decide +kernel
theorem chunk008_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 60 12 = some ⟨-10268696270558909812601363364437952731,-1183180961414780976054095193232511714⟩ := by decide +kernel
theorem chunk008_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 72 12 = some ⟨-4889231245113173497226416981359619465,-503507028012016475405086633661231749⟩ := by decide +kernel
theorem chunk008_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 84 12 = some ⟨-1857251276637208752979341024895130978,-171311061377002915224887916314154030⟩ := by decide +kernel
theorem chunk008_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 96 12 = some ⟨-570593058051886643396110947303134431,-46680613143814200912438969097052849⟩ := by decide +kernel
theorem chunk008_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 108 12 = some ⟨-143492013063547528705388250400572447,-10424289067155491032015902602254559⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk008_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 96 12 12 chunk008_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 84 12 24 chunk008_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 72 12 36 chunk008_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 60 12 48 chunk008_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 48 12 60 chunk008_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 36 12 72 chunk008_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 24 12 84 chunk008_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 12 12 96 chunk008_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 8 0 12 108 chunk008_00 h01
  exact h00
theorem chunk009_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 0 12 = some ⟨-2685693471464931928022554900437234143,-154724263185571841861994355246233674⟩ := by decide +kernel
theorem chunk009_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 12 12 = some ⟨-13372855839681853284411607515884951850,-1949916998537409584630744951862311412⟩ := by decide +kernel
theorem chunk009_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 24 12 = some ⟨-24251743155676629657974738586014355664,-3974076863349490805150568570293723561⟩ := by decide +kernel
theorem chunk009_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 36 12 = some ⟨-27126876561985749907620390411709173437,-4239345959111183696119167575028182449⟩ := by decide +kernel
theorem chunk009_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 48 12 = some ⟨-21328794509044109020157599732360694324,-3051880718726060889455452461896997064⟩ := by decide +kernel
theorem chunk009_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 60 12 = some ⟨-12638893691320316952984392830685900317,-1606439314768487804975434680184910322⟩ := by decide +kernel
theorem chunk009_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 72 12 = some ⟨-5826453504253452114054981043606243003,-653821503142018578875065896325893715⟩ := by decide +kernel
theorem chunk009_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 84 12 = some ⟨-2135292681946597809278665133790871331,-212151213840565145444723217129127131⟩ := by decide +kernel
theorem chunk009_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 96 12 = some ⟨-631894795441925527288694240828215077,-55722573557326389235858478367284929⟩ := by decide +kernel
theorem chunk009_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 108 12 = some ⟨-152863541429020680209180760993498044,-11942329823904824924970240140895011⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk009_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 96 12 12 chunk009_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 84 12 24 chunk009_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 72 12 36 chunk009_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 60 12 48 chunk009_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 48 12 60 chunk009_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 36 12 72 chunk009_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 24 12 84 chunk009_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 12 12 96 chunk009_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 9 0 12 108 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
