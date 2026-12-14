import MathProofs.SequentialMiddleChunksA2505B2563W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P208
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨314976902426059740978487484916572929515,314976902426059740978487484916572929516⟩,⟨789017140577279651151111149716015188434,807285800917991116127863423841176418350⟩,⟨696413931264018087303435829150542747157,696728908166444147044414316635459320090⟩,⟨596686175271213361375130987778951463252,596956046901819970765169491165554335930⟩⟩
def K : DyadicBox := ⟨6015723673751702972768581283217320793613,6030032103479915498897473194612675695142⟩
def mask : ℕ := 1267650600228226586746894155775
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P208

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P209
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨334653070786640961997045856544075474173,334653070786640961997045856544075474174⟩,⟨838305942320535609802599870642909062803,857715820426160785598428530322465440309⟩,⟨739917939509263166975468388818950873396,740252592580049807937465434675494948874⟩,⟨715639487412617124111117899669237504369,715963159727141148138305198583606223289⟩⟩
def K : DyadicBox := ⟨7878970937316119357655358623052001607067,7899639384914298752596932082887833410907⟩
def mask : ℕ := 1267650501058533261234019500031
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P209

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P210
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨313271187168219598960645154791471404903,313271187168219598960645154791471404904⟩,⟨784744323856390095396416112752635869281,802914052712146832136133531730541210770⟩,⟨692642594828933533301986437243943276240,692955866016101752900947082398734747648⟩,⟨587044753746896481976603246034290438429,587310264716478976993327173327838285763⟩⟩
def K : DyadicBox := ⟨5881171281578573096669838184017054673586,5895039025091434399755084878526284699587⟩
def mask : ℕ := 1267650600228228838546741395455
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P210

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P211
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨336358786044481104014888186669176998785,336358786044481104014888186669176998786⟩,⟨842578759041425165557294907606288381956,862087568632005069590158422433100647889⟩,⟨743689275944347720976917780725550344313,744025634730392202080932668912219521315⟩,⟨726638127082944119936354990377437393142,726966773906590860831848592815419047335⟩⟩
def K : DyadicBox := ⟨8071648776959656391044876683369375045363,8092999574009550689480852575199903657184⟩
def mask : ℕ := 1267650576616396987148342919167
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P211
