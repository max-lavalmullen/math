import MathProofs.SequentialLateChunksA2671B2689W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P056
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨2,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨57224549397717710306297152190952662457,57224549397717710306297152190952662458⟩,⟨152846771441304004228119693502034561422,153876813330462923013633042241471709350⟩,⟨126523478718353857487223003494196336692,126580703267751575197529300646387289358⟩,⟨3578137268218974426967033411080458511,3579755602578186988896914475490716523⟩⟩
def K : DyadicBox := ⟨793948620036254625718997528663730930078,794380180080191198755601812119654605395⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P056

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P057
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨2,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨84559770152673316136775600905617425649,84559770152673316136775600905617425650⟩,⟨225859146077790427401327630018904143908,227381221940538547091789590835205257574⟩,⟨186961651807560701978410853602320128109,187046211577713375294547629203225745538⟩,⟨11545193974935968256600562652765170127,11550415681844577921121865485263028642⟩⟩
def K : DyadicBox := ⟨861634525967055795211584056951206064531,862166694126806347995889535083335661387⟩
def mask : ℕ := 1329227995784915872903771875908255743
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P057

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P058
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨2,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨56811153509046342425875179980252944111,56811153509046342425875179980252944112⟩,⟨151742591022662780619512605727255613720,152765191785825614783178358966900166718⟩,⟨125609460408501463103610022936339259429,125666271562010509446035898116319512376⟩,⟨3501149654374874928237281203265557686,3502733168465501285056927192050390596⟩⟩
def K : DyadicBox := ⟨793158938606876961767829431004039540844,793589354895696265622962929832341774929⟩
def mask : ℕ := 1329227995784915872903807060280344575
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P058

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P059
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨2,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨84973166041344684017197573116317143995,84973166041344684017197573116317143996⟩,⟨226963326496431651009934717793683091610,228492843485175855322244274109776800206⟩,⟨187875670117413096362023834160177205372,187960643283454441046041031733293522520⟩,⟨11715349594790950592550253454076348270,11720648260369779606839059538858834186⟩⟩
def K : DyadicBox := ⟨862910180918198443274608827617945546983,863444292701817906860743737686021426242⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P059
