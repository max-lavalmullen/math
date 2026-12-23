import MathProofs.SequentialMiddleChunksA2505B2563W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P136
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨186165823677851488866278568728954981391,186165823677851488866278568728954981392⟩,⟨466345388313017979610027814666032228384,477143006086333365964271971652311617308⟩,⟨411612636151729641883341915459719463855,411798801975407493372208194028448418840⟩,⟨123199720098848506341978306392446776206,123255441365288510189260974102257923555⟩⟩
def K : DyadicBox := ⟨1539919310278681757607828726684905195413,1541680129232452375806804550956560674207⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P136

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P137
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215986064501439422499527785508589268510,215986064501439422499527785508589268511⟩,⟨541045091576105753361317102699016117617,553572283317189239866289714258514295194⟩,⟨477545188612682563146455933759490872675,477761174677184002568955461544999461947⟩,⟨192392016351905633162553957985053549573,192479032189242542087548328838959046437⟩⟩
def K : DyadicBox := ⟨1983524500498721465803078156977906307002,1986247435193626323292850320396686034500⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P137

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P138
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨185714846344755451178545508135464379560,185714846344755451178545508135464379561⟩,⟨465215690093612405202256497879338270797,475987151181608221370612137351195204815⟩,⟨410615525268254302555764118487511743207,410801240114599058006942663995647207590⟩,⟨122306551898411344342883947634792631211,122361869199134280274291855345165671758⟩⟩
def K : DyadicBox := ⟨1534477337476051451998841235377077675880,1536227013162426516015081838540453030700⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P138

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P139
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨216437041834535460187260846102079870342,216437041834535460187260846102079870343⟩,⟨542174789795511327769088419485710075206,554728138221914384459949548559630707690⟩,⟨478542299496157902474033730731698593326,478758736537992437934220991577800673199⟩,⟨193599673821618298100086889329379426158,193687235863147750066663138487827811250⟩⟩
def K : DyadicBox := ⟨1991706585307057291689780965356886855034,1994448180542443606352240319391593777099⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P139
