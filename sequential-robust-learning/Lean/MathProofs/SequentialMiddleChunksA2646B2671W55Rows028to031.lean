import MathProofs.SequentialMiddleChunksA2646B2671W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P029
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨56240225124054946436102995918083301164,56240225124054946436102995918083301165⟩,⟨148811635678249388269928527199248414879,150217641306350761930831102097200497412⟩,⟨124347137749285486570223723974882178873,124403377974409541516659826970800262178⟩,⟨3396651608490117841160288597194923599,3398187859782967283874517583444220266⟩⟩
def K : DyadicBox := ⟨792079021307376152864393434467030745087,792507874623970234548691629680265040164⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P029

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P031
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨57945940381895088453945326043184825775,57945940381895088453945326043184825776⟩,⟨153324958250494404049139332710267049000,154773606760041781260487965861346669648⟩,⟨128118474184370040571673115881481649788,128176420124751935660127061207524834617⟩,⟨3715171772591091543395355081153717150,3716852085468789911348044070335604858⟩⟩
def K : DyadicBox := ⟨795342270329856579725172228609027161868,795775850638365526391773197833814611944⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P031
