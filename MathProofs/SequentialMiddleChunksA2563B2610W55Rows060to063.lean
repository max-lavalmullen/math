import MathProofs.SequentialMiddleChunksA2563B2610W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P060
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨107087997395592616039637320499178514712,107087997395592616039637320499178514713⟩,⟨274466537324903874909590452439394533206,279499673202496727863453406502855923402⟩,⟨236771562241655274063638115623683696028,236878650239050866679677752944182874546⟩,⟨23449427482799373035788001111262943018,23460033284465044394013142676668308443⟩⟩
def K : DyadicBox := ⟨943851810636159709896184977292674857209,944512638849993071454425472217905991472⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P060

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P061
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨109455327008640951618873793321037619849,109455327008640951618873793321037619850⟩,⟨280534003123146758999173532281819419672,285678403492552883725260600567908187809⟩,⟨242005728016105144029329957032814177486,242115183343113784980948830826135215109⟩,⟨25039206453322751925414568970695145470,25050531286634973884675272077420923470⟩⟩
def K : DyadicBox := ⟨954120803173037161532603922415909305228,954798169167398827036334929971206633762⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P061

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P062
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨104748411812226804736047848879908080989,104748411812226804736047848879908080990⟩,⟨268470179474737300538490636679204411574,273393354829911960361084885576560091385⟩,⟨231598738516833465271401793873476767066,231703486928645692076137841722356675150⟩,⟨21945839235221973646760823325653357544,21955764987928993987623220803412585660⟩⟩
def K : DyadicBox := ⟨934028855148462018155353851527791638518,934673958639781140246271641533226050512⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P062

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P063
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨111794912592006762922463264940308053573,111794912592006762922463264940308053574⟩,⟨286530360973313333370273348042009541307,291784721865137651227629121494204019829⟩,⟨247178551740926952821566278783021106449,247290346653518959584488742047961414506⟩,⟨26679394863876576625339965483678370329,26691461528220256669042064065986682576⟩⟩
def K : DyadicBox := ⟨964603415540726926406748334587638040043,965297766642358096660427402161216122968⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P063
