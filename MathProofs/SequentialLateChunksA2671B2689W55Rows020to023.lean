import MathProofs.SequentialLateChunksA2671B2689W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P020
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨1,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨41450269792470154125771775885618936577,41450269792470154125771775885618936578⟩,⟨110713670615687781669936413390488179597,111459775471952244444200305356429320459⟩,⟨91646546511151510772081396483103468771,91687996780943980926207168258989087711⟩,⟨1359852918009572813554059989640208786,1360467957773484877241782314375459902⟩⟩
def K : DyadicBox := ⟨768285960850354314822790414068118141439,768680720068953913667163471875836165722⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P020

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P021
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨1,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨43620321937764461740071875972323116286,43620321937764461740071875972323116287⟩,⟨116509879895768877307731980722075043599,117295045690648637619053274489576859696⟩,⟨96444531804397224907298917774806410108,96488152126334989369038989650778733227⟩,⟨1584807260716841455576429292817988059,1585524043738423021137522205207322295⟩⟩
def K : DyadicBox := ⟨771285728340320414171849391690345129292,771684749695015120128403983584355019819⟩
def mask : ℕ := 1329227995784915836010318912861241343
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P021

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P022
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨1,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨39305649674384827097481426901287705664,39305649674384827097481426901287705665⟩,⟨104985390280281873177372891253339461828,105692891974420800065127556937562640534⟩,⟨86904791430064852712531434878747117223,86944097079739237539628916305648404932⟩,⟨1159510777452074799738635846302317747,1160035205664400478074112388973643991⟩⟩
def K : DyadicBox := ⟨765482318486190334780750863020473205339,765873103821013952397245147522778645155⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P022

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P023
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨1,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨45764942055849788768362224956654347199,45764942055849788768362224956654347200⟩,⟨122238160231174785800295502859223761368,123061929188180081998126022908443539621⟩,⟨101186286885483882966848879379162761656,101232051827539732755617241604119416007⟩,⟨1830242361820376693797986651963000630,1831070151219662255396267062027208232⟩⟩
def K : DyadicBox := ⟨774413097802922259057218096380806271289,774816573847903876509432820187369958506⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P023
