import MathProofs.SequentialLateChunksA2689B2700W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P064
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨3,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨93950457335238336013616706680668449637,93950457335238336013616706680668449638⟩,⟨252632779774455885540615324264317461073,253666234805143507236765108037804814023⟩,⟨207724461168211960926106538470957942147,207818411625547199262120155177638610600⟩,⟨15834579985777485164808060732543904568,15841741713496063855520321275616063734⟩⟩
def K : DyadicBox := ⟨892670026777414748484737320903310865975,893249961208337227611533744782688811061⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P064

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P065
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨3,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨104547590035309101006685147654529673711,104547590035309101006685147654529673712⟩,⟨281128469604946172606976362043030292608,282278493095334572718049898667230119023⟩,⟨231154721568068422325780861464165108574,231259269158103731426787546611819638252⟩,⟨21819858563669799090319485745705494524,21829727337330436719939711655133674307⟩⟩
def K : DyadicBox := ⟨933200516389066724958722833885937798656,933844298130713326252834200034947713095⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P065

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P066
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨3,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨92005730660039087994460327864348635529,92005730660039087994460327864348635530⟩,⟨247403409744845107617103821627233480937,248415472782105537585042885233741315932⟩,⟨203424670489346423555751784908074833154,203516676220006462643746245235939181793⟩,⟨14871490172157518536190409864405805847,14878216309729729082792033749464334030⟩⟩
def K : DyadicBox := ⟨885881552674628231612714618567381247808,886450954321106503837789161877891748702⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P066

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P067
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨3,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨106492316710508349025841526470849487820,106492316710508349025841526470849487821⟩,⟨286357839634556950530487864680114272747,287529255118372542369772121471293617117⟩,⟨235454512246933959696135615027048217569,235561004563644468045161456553519067061⟩,⟨23060285397187203748239910843382306166,23070715196100449882906686017893107755⟩⟩
def K : DyadicBox := ⟨941320391206196642187166462259167698993,941977158189020552048011162050107549067⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P067
