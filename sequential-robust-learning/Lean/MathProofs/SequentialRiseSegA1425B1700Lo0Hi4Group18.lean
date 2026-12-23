import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 0 12 = some ⟨-43096690016380147293116975653855881366,28697785256211471705534152912573402026⟩ := by decide +kernel
theorem chunk036_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 12 12 = some ⟨-151483820069694978211553983728495366583,99718162373438552690669367463372231999⟩ := by decide +kernel
theorem chunk036_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 24 12 = some ⟨-178357444628362104895960494232803363291,85554097069891588024979845436769805805⟩ := by decide +kernel
theorem chunk036_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 36 12 = some ⟨-132187367966691765139404432833828656431,9448344542488889116466264100642667314⟩ := by decide +kernel
theorem chunk036_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 48 12 = some ⟨-73985293400743523955527496920749053273,-12669266644804919125074764154712142156⟩ := by decide +kernel
theorem chunk036_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 60 12 = some ⟨-26898244267599595817544534542190024222,-5892272191810405629663964755359356792⟩ := by decide +kernel
theorem chunk036_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 72 12 = some ⟨-6557796236707120215502168421368682893,-1431381653077875604772128313369393548⟩ := by decide +kernel
theorem chunk036_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 84 12 = some ⟨-1165230305068385125869854901208467150,-235250309507086207664259138373192234⟩ := by decide +kernel
theorem chunk036_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 96 12 = some ⟨-161028657470663923730512659684233990,-29163485378249687254753048531995334⟩ := by decide +kernel
theorem chunk036_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 108 12 = some ⟨-18086401743856392362059223571258761,-2876875595642691390745219160747661⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk036_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 96 12 12 chunk036_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 84 12 24 chunk036_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 72 12 36 chunk036_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 60 12 48 chunk036_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 48 12 60 chunk036_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 36 12 72 chunk036_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 24 12 84 chunk036_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 12 12 96 chunk036_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 36 0 12 108 chunk036_00 h01
  exact h00
theorem chunk037_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 0 12 = some ⟨-40572561179384731027495592882734594043,37230001525619363430603233155981557989⟩ := by decide +kernel
theorem chunk037_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 12 12 = some ⟨-138165848040157126404740327578731801015,132682392699790919502662273952617651369⟩ := by decide +kernel
theorem chunk037_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 24 12 = some ⟨-163862429339261238506780752828217988138,119310863813072980140750025531251765767⟩ := by decide +kernel
theorem chunk037_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 36 12 = some ⟨-125621107411424286769929129789852974755,23532232868438711744422417303337692570⟩ := by decide +kernel
theorem chunk037_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 48 12 = some ⟨-73005215782462833823177738176806240118,-11016816514945275769940446142738833770⟩ := by decide +kernel
theorem chunk037_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 60 12 = some ⟨-27008042563553777365672987599605435948,-5837191048185233518545242969619981392⟩ := by decide +kernel
theorem chunk037_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 72 12 = some ⟨-6569750262982708380312487543019954112,-1434814945583524499547588829729142971⟩ := by decide +kernel
theorem chunk037_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 84 12 = some ⟨-1152308195423248595315457114060958494,-232316611935959466080908383034995752⟩ := by decide +kernel
theorem chunk037_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 96 12 = some ⟨-156029813684596287508081024687596687,-28164621032078929447933462056971692⟩ := by decide +kernel
theorem chunk037_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 108 12 = some ⟨-17064532487351939318419684174590510,-2705221523850914534401811759421620⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk037_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 96 12 12 chunk037_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 84 12 24 chunk037_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 72 12 36 chunk037_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 60 12 48 chunk037_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 48 12 60 chunk037_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 36 12 72 chunk037_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 24 12 84 chunk037_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 12 12 96 chunk037_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 37 0 12 108 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
