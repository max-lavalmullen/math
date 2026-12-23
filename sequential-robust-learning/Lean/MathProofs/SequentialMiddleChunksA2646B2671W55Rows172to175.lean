import MathProofs.SequentialMiddleChunksA2646B2671W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P172
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨249966524016398128708497627995193738901,249966524016398128708497627995193738902⟩,⟨661411422547389448562684723675282633131,667660585647799401780397164375162476608⟩,⟨552675984600256262574488255497373356709,552925951124272660703196753125368550452⟩,⟨298232799824462638214953556215207443621,298367685758349776450238474151080445641⟩⟩
def K : DyadicBox := ⟨2770702251569433777117178447220350384540,2775344937034256955735812800431906864622⟩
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

theorem detail3 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel

theorem detail4 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P172

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P173
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨275924406679597678462172219853902587893,275924406679597678462172219853902587894⟩,⟨730095980074215457210907693733426247564,736994090241205399172461999229773812265⟩,⟨610068863168590467079862778096978621831,610344787575270064758324950316832524422⟩,⟨401125438330674080284615941217206315172,401306860962212150877236753492745531064⟩⟩
def K : DyadicBox := ⟨3696035316665184700504516534701384218342,3703193890397810419124953512815121772053⟩
def mask : ℕ := 1267650600228229400397158023167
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

theorem detail3 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel

theorem detail4 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P173

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P174
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248835588510173803832701368863936117618,248835588510173803832701368863936117619⟩,⟨658418967197919884941327822013974967216,664639856910674230037145356235573370161⟩,⟨550175486195994280274102726558162756053,550424321784504454077935427927026692174⟩,⟨294203159650701061684819710004282753295,294336223042673337153695702636577770381⟩⟩
def K : DyadicBox := ⟨2737904703184869420204945167180573943329,2742462884667919181410594270409935694984⟩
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

theorem detail3 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel

theorem detail4 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P174

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P175
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277055342185822003337968478985160209176,277055342185822003337968478985160209177⟩,⟨733088435423685020832264595394733913479,740014818978330570915713807369362918712⟩,⟨612569361572852449380248307036189222487,612846416915038271383586275515174382700⟩,⟨406077978588900451213438213808584910125,406261641175326910033525702824328277349⟩⟩
def K : DyadicBox := ⟨3745151153799390464934829709405321040211,3752449675855841357816835668228440264726⟩
def mask : ℕ := 1267650600228229400397158023167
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

theorem detail3 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel

theorem detail4 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P175
