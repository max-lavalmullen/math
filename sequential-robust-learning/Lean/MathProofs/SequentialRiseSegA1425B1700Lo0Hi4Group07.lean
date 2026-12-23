import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 0 12 = some ⟨-8511285885513811987951208664225984503,-1232692503681237861462308871512150087⟩ := by decide +kernel
theorem chunk014_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 12 12 = some ⟨-39871491110094758219839737508526290982,-9491980650710514299048908416253975418⟩ := by decide +kernel
theorem chunk014_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 24 12 = some ⟨-66856759145349587999656110430132568773,-16228906918115535882652709931908465122⟩ := by decide +kernel
theorem chunk014_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 36 12 = some ⟨-67020705505101409957826752648552859453,-14723214248317459809796377374138788731⟩ := by decide +kernel
theorem chunk014_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 48 12 = some ⟨-45949601097924625068776130616034186937,-8699825357979169850414765715517027783⟩ := by decide +kernel
theorem chunk014_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 60 12 = some ⟨-23141303174587431521859193652871133471,-3773972522057803416575228428209160365⟩ := by decide +kernel
theorem chunk014_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 72 12 = some ⟨-8946002849670158884080775437859986619,-1269553534594350073633811445941663106⟩ := by decide +kernel
theorem chunk014_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 84 12 = some ⟨-2727482848509952010383953605754386024,-342221493201205598870863261943529896⟩ := by decide +kernel
theorem chunk014_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 96 12 = some ⟨-671140635596416642069025348722596770,-74843359804746143545618039337471217⟩ := by decide +kernel
theorem chunk014_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 108 12 = some ⟨-134673517599607840552643929417460409,-13505807557956384072721427968520902⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk014_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 96 12 12 chunk014_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 84 12 24 chunk014_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 72 12 36 chunk014_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 60 12 48 chunk014_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 48 12 60 chunk014_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 36 12 72 chunk014_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 24 12 84 chunk014_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 12 12 96 chunk014_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 14 0 12 108 chunk014_00 h01
  exact h00
theorem chunk015_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 0 12 = some ⟨-10246791391933743338303296980067636544,-1589914223841746692595874457678483247⟩ := by decide +kernel
theorem chunk015_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 12 12 = some ⟨-47229764441103745008710587641569913328,-11752186700357931967433889082033259189⟩ := by decide +kernel
theorem chunk015_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 24 12 = some ⟨-77400978821354546011966113935998305844,-19672266727638348693360137460038723964⟩ := by decide +kernel
theorem chunk015_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 36 12 = some ⟨-75776526751960174071341830661804755720,-17258538693266447435605085077759650158⟩ := by decide +kernel
theorem chunk015_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 48 12 = some ⟨-50496795710348642934127528465034413396,-9814405709653434835382740746576724639⟩ := by decide +kernel
theorem chunk015_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 60 12 = some ⟨-24608145643802083500903838168967886215,-4124322544821403216169135377501442836⟩ := by decide +kernel
theorem chunk015_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 72 12 = some ⟨-9203506740768316006469135832196982788,-1341448394504156552876017474056256281⟩ := by decide +kernel
theorem chunk015_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 84 12 = some ⟨-2709283129768455230982636729652036384,-349687824464780392581814373248003194⟩ := by decide +kernel
theorem chunk015_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 96 12 = some ⟨-643353677729884693310462099215589264,-74076049216981859874455103666427559⟩ := by decide +kernel
theorem chunk015_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 108 12 = some ⟨-124575640976823448552699077326799128,-12975768564517139121318227519322401⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk015_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 96 12 12 chunk015_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 84 12 24 chunk015_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 72 12 36 chunk015_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 60 12 48 chunk015_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 48 12 60 chunk015_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 36 12 72 chunk015_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 24 12 84 chunk015_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 12 12 96 chunk015_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 15 0 12 108 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
