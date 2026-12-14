import MathProofs.SequentialLateChunksA2689B2700W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P025
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨1,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨47833862215152690429456046415901638469,47833862215152690429456046415901638470⟩,⟨128625255496545584564807308812359505843,129151427980912264159531325322934423870⟩,⟨105760669357702598539527318625558522654,105808503219917751229956774671974424296⟩,⟨2089855205267068870854358464902493357,2090800413410563700737151028658668165⟩⟩
def K : DyadicBox := ⟨777585171463043881010809323851336863413,777993177565351902233493390745354613522⟩
def mask : ℕ := 1329227995784915872903807060280344575
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact False.elim (h (by decide +kernel))
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P025

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P027
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨1,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨49778588890351938448612425232221452577,49778588890351938448612425232221452578⟩,⟨133854625526156362488318811449443485979,134402190003950233811253548126997921961⟩,⟨110060460036568135909882072188441631647,110110238625458487848330684613673853103⟩,⟨2355253165478694758721512504729501220,2356318408882348623379459819295186208⟩⟩
def K : DyadicBox := ⟨780707300043036797817202350836764987448,781119776325238236492496544389273510799⟩
def mask : ℕ := 1329227995784915872903807060280344575
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact False.elim (h (by decide +kernel))
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P027
