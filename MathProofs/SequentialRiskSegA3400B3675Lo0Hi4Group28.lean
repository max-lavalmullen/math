import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk056_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 0 12 = some ⟨2761163954807661966468703382829059289,9944538614140670440494859909605659321⟩ := by decide +kernel
theorem chunk056_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 12 12 = some ⟨16859110024914596697232940348468448347,41099835729334766830932627279051589730⟩ := by decide +kernel
theorem chunk056_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 24 12 = some ⟨32658163768039677036069801450359593121,66806889718946651354392956224186432814⟩ := by decide +kernel
theorem chunk056_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 36 12 = some ⟨40748068265888752144700732624763142520,76755019740157184794404961832510159614⟩ := by decide +kernel
theorem chunk056_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 48 12 = some ⟨37457214596143046929793662685208732207,67122311471223179670104243065202145232⟩ := by decide +kernel
theorem chunk056_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 60 12 = some ⟨26263818914292153196647001203845808370,45079988115755829227707683086814592237⟩ := by decide +kernel
theorem chunk056_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 72 12 = some ⟨14478278118466452090331176850225265789,23778790083730542825187666828358324050⟩ := by decide +kernel
theorem chunk056_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 84 12 = some ⟨6496633767401053015437025033241190893,10119931433206786192989357008860548717⟩ := by decide +kernel
theorem chunk056_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 96 12 = some ⟨2412843583445334414606344404815446029,3661641478590245061075786323433502294⟩ := by decide +kernel
theorem chunk056_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 108 12 = some ⟨716456861579157686417378024279793414,1215073491533080180977795680676658551⟩ := by decide +kernel
theorem chunk056_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 120 12 = some ⟨184506126518470098157985905731941901,354079826642491994478854690000365987⟩ := by decide +kernel
theorem chunk056_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 132 12 = some ⟨41892873818548770746374166287583941,90949680701031227394604428997160420⟩ := by decide +kernel

theorem row056 : row 56 = some (R 56) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk056_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 120 12 12 chunk056_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 108 12 24 chunk056_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 96 12 36 chunk056_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 84 12 48 chunk056_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 72 12 60 chunk056_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 60 12 72 chunk056_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 48 12 84 chunk056_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 36 12 96 chunk056_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 24 12 108 chunk056_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 12 12 120 chunk056_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 56 0 12 132 chunk056_00 h01
  exact h00
theorem chunk057_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 0 12 = some ⟨2534462165608182581668665169410501347,9296162963863853636580329898164845725⟩ := by decide +kernel
theorem chunk057_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 12 12 = some ⟨15551344888800293919513802849817576326,38483460095473997453333617007117886912⟩ := by decide +kernel
theorem chunk057_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 24 12 = some ⟨30405415412896026665248909415315707419,63309805356133529224565809008751265681⟩ := by decide +kernel
theorem chunk057_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 36 12 = some ⟨38433743929457358460242104056793939711,73775591308071219313367447022711076336⟩ := by decide +kernel
theorem chunk057_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 48 12 = some ⟨35669195763760586624946214497072374249,65113309130984919141309696400723135018⟩ := by decide +kernel
theorem chunk057_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 60 12 = some ⟨25148202856787229331814529282999831427,43986758565347476863397181253508494594⟩ := by decide +kernel
theorem chunk057_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 72 12 = some ⟨13856845051308987106847136129872402122,23174522460345982719555646129052191587⟩ := by decide +kernel
theorem chunk057_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 84 12 = some ⟨6202964214342381615655901830097440885,9844708026486625469015598456873578339⟩ := by decide +kernel
theorem chunk057_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 96 12 = some ⟨2307036882025169590420528384980580513,3518436539762000555316078505487786603⟩ := by decide +kernel
theorem chunk057_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 108 12 = some ⟨687580540833442542592669060463400224,1152673035459484165125237230101977379⟩ := by decide +kernel
theorem chunk057_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 120 12 = some ⟨176081660708236109536417286956524266,334898788896313691629058635314674833⟩ := by decide +kernel
theorem chunk057_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 132 12 = some ⟨39870671390127004716156925965707812,85614677804326523854909699683848743⟩ := by decide +kernel

theorem row057 : row 57 = some (R 57) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk057_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 120 12 12 chunk057_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 108 12 24 chunk057_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 96 12 36 chunk057_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 84 12 48 chunk057_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 72 12 60 chunk057_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 60 12 72 chunk057_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 48 12 84 chunk057_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 36 12 96 chunk057_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 24 12 108 chunk057_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 12 12 120 chunk057_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 57 0 12 132 chunk057_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
