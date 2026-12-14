import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 0 12 = some ⟨-71148585164938685121885925975789537711,813813766047136988489287070616841500⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 12 12 = some ⟨-201639961312844532617595373956676530528,-22048098992213852805134256440225729675⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 24 12 = some ⟨-122156374113396344992287232812815022983,-21541136302613760139552362678346950974⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 36 12 = some ⟨-29864803679311259394074865552205818715,-3355847744236386183082004803942740236⟩ := by decide +kernel
theorem chunk018_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 48 12 = some ⟨-2055943878655136694034423758279093344,2180390883336398755774586429614303765⟩ := by decide +kernel
theorem chunk018_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 60 12 = some ⟨99334259901509483995745748362400773,1008478662375633777265294040312805402⟩ := by decide +kernel
theorem chunk018_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 72 12 = some ⟨24981194201784518492362733308109174,169582025876730581331809334526324270⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk018_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 60 12 12 chunk018_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 48 12 24 chunk018_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 36 12 36 chunk018_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 24 12 48 chunk018_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 12 12 60 chunk018_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 0 12 72 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 0 12 = some ⟨-86442630210412295222291759996463363868,-2097392987708974232475788088034734846⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 12 12 = some ⟨-237245115432830132277457805620803487631,-32289139993453356928692269799371047834⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 24 12 = some ⟨-135718646949024424761812161243430754359,-28851058265629613421663425184449963096⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 36 12 = some ⟨-32193714348852448410955109103865891648,-4772147572303757831720403802511559110⟩ := by decide +kernel
theorem chunk019_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 48 12 = some ⟨-2190644236858561353317877446339489345,1931525820921089873571658929204901355⟩ := by decide +kernel
theorem chunk019_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 60 12 = some ⟨100139347672669917766917972928428475,979156075338023649131808251882384408⟩ := by decide +kernel
theorem chunk019_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 72 12 = some ⟨23974086158921894116342840703774108,161905812400715498481011049295255850⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk019_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 60 12 12 chunk019_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 48 12 24 chunk019_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 36 12 36 chunk019_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 24 12 48 chunk019_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 12 12 60 chunk019_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 0 12 72 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
