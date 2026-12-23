import MathProofs.SequentialMiddleChunksA2610B2646W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P053
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨2,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨90315842904540334754876979436574472554,90315842904540334754876979436574472555⟩,⟨235724349980850273710228916329459373365,238975720325413725761404487589176054381⟩,⟨199688328661938680143033001534266158816,199778644504843220477787878513702733292⟩,⟨14067005947107996567454688317772126284,14073368229309311807874161265903185594⟩⟩
def K : DyadicBox := ⟨880138686856047931613849745548937156977,880699214844207404069140911207114747927⟩
def mask : ℕ := 1267650600228229260759214850047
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P053

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P055
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨2,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨91446778410764659630673238567832093837,91446778410764659630673238567832093838⟩,⟨238676091652095761636057152662041764914,241968175674883289382761389250483720296⟩,⟨202188827066200662443418530473476759473,202280273844611427103049203712044591570⟩,⟨14602092102238950307873709590923975214,14608696395365245626873200187753882036⟩⟩
def K : DyadicBox := ⟨883966094465139991940237945573322614720,884532532657869220209120993884181990922⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P055
