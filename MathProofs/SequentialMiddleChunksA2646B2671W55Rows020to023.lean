import MathProofs.SequentialMiddleChunksA2646B2671W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P020
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨45218476137240168137205573693402476266,45218476137240168137205573693402476267⟩,⟨119648087859137484891045947992742952199,120778549762568489094476087335078014110⟩,⟨99978050739438011751361523436112875024,100023269215575251919498729009806277503⟩,⟨1765458934876440136605120707812382256,1766257423766026948064462689136585058⟩⟩
def K : DyadicBox := ⟨773600756121450959798690893738520455047,774003073947984506268037301415503752671⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact False.elim (h (by decide +kernel))
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P020

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P021
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨47585805750288503716442046515261581403,47585805750288503716442046515261581404⟩,⟨125912042015263380833705655079382144392,127101687159020593426616706242263683931⟩,⟨105212216513887881717053364845243356482,105259802319638170220769806891758618066⟩,⟨2057510853883322340522967556716366166,2058441433193084132626324846429942095⟩⟩
def K : DyadicBox := ⟨777196755983306325647081687573270019633,777604206756253711307611210803439015823⟩
def mask : ℕ := 1267650600219006029459848429567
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P021

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P022
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨42878890553874356833616102074132042542,42878890553874356833616102074132042543⟩,⟨113457544405551548181748206088153384566,114529516669398407102588608640006685633⟩,⟨94805227014616202959125201685905946060,94848105905170077315958817787980078106⟩,⟨1505360348187216569457823247490912900,1506041198638680710827998653753911959⟩⟩
def K : DyadicBox := ⟨770242274901133383584111113451414154869,770639812492960013340711944966745713726⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact False.elim (h (by decide +kernel))
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P022

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P023
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨49925391333654315020031518134532015126,49925391333654315020031518134532015127⟩,⟨132102585468849317543003396983971712023,133350720252190675418504184937335012405⟩,⟨110385040238709690509289686595450285443,110434965630043344824309718113584817461⟩,⟨2376152367562442469483787328769395259,2377227063341529960424304645516916474⟩⟩
def K : DyadicBox := ⟨780948551371163878781620521008488650735,781361373541977784426377077130676737178⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P023
