import MathProofs.SequentialMiddleChunksA2505B2563W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P104
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨164360929260430632644559063184687074414,164360929260430632644559063184687074415⟩,⟨411724127797378734774620453277641121406,421257061694483711468004878942352971726⟩,⟨363402014594812128777120088701343121529,363566375524072559409764647764527808607⟩,⟨84782382487783719629496615844586596946,84820728205779098968994352893815265697⟩⟩
def K : DyadicBox := ⟨1310474631588775194453262692219185416208,1311781588911006726373689708355923011794⟩
def mask : ℕ := 1267650599047637780779291901951
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P104

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P105
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨175921437660507830818815544247081137041,175921437660507830818815544247081137042⟩,⟨440683201339572116201132938338938248287,450886644723881570388624239905268954239⟩,⟨388962298667382813940401168330296393997,389138220105043321771219983874543475138⟩,⟨103959970858711522372000525478201526538,104006990293744860916718752762452183046⟩⟩
def K : DyadicBox := ⟨1423941789620967474168867442014959198932,1425469003742187585339887599250150053052⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P105

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P106
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨162239409251122362078206649930520004478,162239409251122362078206649930520004479⟩,⟨406409720174061517005907658075952611217,415819605910626614006443643771922771480⟩,⟨358711333854231542554914902996379729900,358873573263482664916993109646310249908⟩,⟨81541542285560294919566608403892120969,81578422223274252538254788688109168519⟩⟩
def K : DyadicBox := ⟨1291446821580226824633251986123600637449,1292717694984646460895728470083622322388⟩
def mask : ℕ := 1267650599047637780779291901951
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P106

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P107
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨178042957669816101385167957501248206977,178042957669816101385167957501248206978⟩,⟨445997608962889333969845733540626758477,456324100507738667850185475075699154485⟩,⟨393652979407963400162606354035259785626,393831022365633216263991521992761033836⟩,⟨107766617873665493616328636659914769842,107815358994368191713848459652524410180⟩⟩
def K : DyadicBox := ⟨1446693510049055800035659097054893135178,1448265897096391599472728062113408752715⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P107
