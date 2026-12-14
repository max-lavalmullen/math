import MathProofs.SequentialMiddleChunksA2353B2435W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P112
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨157162242128869456854850007786529681232,157162242128869456854850007786529681233⟩,⟨369802755729229831979462068321704339938,382690059583797127441559768960199773803⟩,⟨347485717346930369106073367216017125203,347642879589059238562928217223803654888⟩,⟨74123258094646259828836539869031331545,74156782860858221049926018177429807956⟩⟩
def K : DyadicBox := ⟨1247986628639216440235335450127113069499,1249176044344394706653763222523258814128⟩
def mask : ℕ := 1267650297996017893102011285503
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P112

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P113
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨183120124792069006608524599645238530223,183120124792069006608524599645238530224⟩,⟨430881653635738372549858382965246261614,445897503868688031091757400136155821096⟩,⟨404878595915264573611447889815622390322,405061716040056642618056414415267628856⟩,⟨117251411480112993074720496378879265862,117304442421533216047617249204016705608⟩⟩
def K : DyadicBox := ⟨1503789058359266349106666046918976831202,1505476224489987182309451229359834877223⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P113

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P115
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨184251060298293331484320858776496151507,184251060298293331484320858776496151508⟩,⟨433542744881884208982606980701095444495,448651331826344262164321291120768128923⟩,⟨407379094319526555911833418754832990981,407563345379824849243317739613609487136⟩,⟨119437262232948072581982388919750386834,119491281799765326346153344319533177607⟩⟩
def K : DyadicBox := ⟨1517035653832504494584084747063130208934,1518749733236630396283075884912621816471⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P115
