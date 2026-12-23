import MathProofs.SequentialLateChunksA2689B2700W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P029
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨1,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨51553539697050367566427746258243026067,51553539697050367566427746258243026068⟩,⟨138627468245368438386124209688415497094,139194557182035992429354914897256170384⟩,⟨113984876270178362689371746976975330634,114036429809875413056938174723233573663⟩,⟨2616286626678441462143717663695858396,2617469931349033249326957698821908089⟩⟩
def K : DyadicBox := ⟨783677016749212662377340677471106057467,784093755490803662907550585512288005042⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P029

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P031
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨1,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨53117112016737164416116548872919423627,53117112016737164416116548872919423628⟩,⟨142831914213006235114937399919280330132,143416202445190343923514681956882443796⟩,⟨117441934669005870524033689558024845639,117495051781022607688449806106897765066⟩,⟨2861628257707605812650010192717359679,2862922526480879266206161260194843789⟩⟩
def K : DyadicBox := ⟨786389074966553824786514060139285132533,786809715257106975926792376099607544726⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P031
