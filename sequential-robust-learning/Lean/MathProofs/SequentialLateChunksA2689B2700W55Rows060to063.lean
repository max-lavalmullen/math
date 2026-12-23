import MathProofs.SequentialLateChunksA2689B2700W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P060
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨3,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨98163997612626564703000877124246971820,98163997612626564703000877124246971821⟩,⟨263962989580352832486369358587100107223,265042793554091724698102368235466823917⟩,⟨217040598721517334558334939321710054693,217138762719129961123037940198834301669⟩,⟨18062030080790489300135317985585056226,18070199248624406301175632466808749154⟩⟩
def K : DyadicBox := ⟨908054495689408803530851957287246086409,908658472773745982373918676434559294124⟩
def mask : ℕ := 1329227995784915872903807060280344575
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P060

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P061
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨3,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨100334049757920872317300977210951151529,100334049757920872317300977210951151530⟩,⟨269798259799049225661222327720247646461,270901934346386355256712638469568109132⟩,⟨221838584014763048693552460613412996030,221938918064520969565869761590623947185⟩,⟨19286564692923948386994670891200948277,19295287698212471203994668480930121030⟩⟩
def K : DyadicBox := ⟨916348855702919031920957853513724844957,916965893365664174874621548239595438808⟩
def mask : ℕ := 1329227995784915872903807060280344575
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P061

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P062
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨3,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨96019377494541237674710528139915740906,96019377494541237674710528139915740907⟩,⟨258196106082821388107296610168233427296,259252319235261341721718425977772500450⟩,⟨212298843640430676498784977717353703143,212394863017925217736459688245493618887⟩,⟨16903884272037295673517740651877672968,16911529629012436919864876672073004347⟩⟩
def K : DyadicBox := ⟨900106906280958707541438717309794133872,900698433226121923540272427567608942985⟩
def mask : ℕ := 1329227995784915872903807060280344575
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P062

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P063
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨3,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨102478669876006199345591326195282382442,102478669876006199345591326195282382443⟩,⟨275565143296580670040295076139114326386,276692408665216738233096580727262432597⟩,⟨226580339095849706753102422217769347579,226682817765725712952448013543964629965⟩,⟨20549927409617895537226559061791615109,20559221813692801867184599115641362564⟩⟩
def K : DyadicBox := ⟨924801065552928352670652053716236999921,925431482335713795966274387270423550431⟩
def mask : ℕ := 1329227995784915872903807060280344575
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P063
