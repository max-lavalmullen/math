import MathProofs.SequentialMiddleChunksA2435B2505W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P184
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨288099971777135528449422556796239151307,288099971777135528449422556796239151308⟩,⟨701523431277325011774343925798842333432,721690429301724498765803504774579074028⟩,⟨636989037599246653401673273076484763539,637277137571023788930122695633281002694⟩,⟨456603777188993213368086746630161529984,456810291787450469457353181160523430279⟩⟩
def K : DyadicBox := ⟨4272602756548472117174882906534471971790,4281439549107676661706600844704381166164⟩
def mask : ℕ := 1267650600228229400397188431871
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
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P184

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P185
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨299660480177212726623679037858633213934,299660480177212726623679037858633213935⟩,⟨729673269231512989328658457185771875928,750649502843917880192315989835876200908⟩,⟨662549321671817338564954352705438036007,662848982151994551291578031743296669225⟩,⟨513804928643084018832826973067178021925,514037314409091745661787998382902661476⟩⟩
def K : DyadicBox := ⟨4931558843243597111425622102824593984568,4942399868863318764335054050162332835999⟩
def mask : ℕ := 1267650600228229390501584830463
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
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P185

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P186
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨285978451767827257883070143542072081371,285978451767827257883070143542072081372⟩,⟨696357530054659372945275799524945518138,716376021678407280997090709572890563838⟩,⟨632298356858666067179468087371521371911,632584335310433894437351157515063443996⟩,⟨446590812742601512026062384955677097553,446792798637102914790434190647651623614⟩⟩
def K : DyadicBox := ⟨4164157946676635075388303773715164257816,4172673387473024614954616833530207831820⟩
def mask : ℕ := 1267650600228229395999141920767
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
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P186

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P187
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨301782000186520997190031451112800283870,301782000186520997190031451112800283871⟩,⟨734839170454178628157726583459668691223,755963910467235097961028785037564711098⟩,⟨667240002412397924787159538410401427636,667541784412584445784349569861514227923⟩,⟨524795195766010300552448059385240325193,525032552254371227870653598986952328968⟩⟩
def K : DyadicBox := ⟨5066193213414823891415568890866590826648,5077453939485285653923883545968475530834⟩
def mask : ℕ := 1267650600228229392700608086015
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
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P187
