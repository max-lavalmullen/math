import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P336
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨320626337039161824244871195902128641757,320626337039161824244871195902128641758⟩,⟨865691110005736925461152228935747332743,865691110005736925461152228935747332748⟩,⟨708904831193586793405410214139606426924,709225457530625955229655085335508555570⟩,⟨641252674078323648489742391804257283514,641252674078323648489742391804257283516⟩⟩
def K : DyadicBox := ⟨3244715951075244815900700603094630816017,3252656585062448651971811141573003729235⟩
def obs : Array DyadicBox := #[⟨953870939318598900542931647765344126,961199014441798384604075928424354032⟩,⟨3336725226236826009164966188679505606,3353181488051361847421025328113711115⟩,⟨5297993533593506337402326521153124333,5311213993868376925824421220881552534⟩,⟨2802607734396214814885151960828082132,2805483500312358522641233438408100161⟩,⟨167628581179506498928337371234411088,167713705709558294946244868054990313⟩,⟨151826702465086869786705717257456696,151961967392764040064462488895001031⟩,⟨19193130347858325697610432657975958,19235749838466608784495796804761873⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P336


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P337
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨339921786983836369536973630288950827539,339921786983836369536973630288950827540⟩,⟨917788824856358197749828801780167234355,917788824856358197749828801780167234359⟩,⟨751567071021262213046248696568870279688,751906992808246049415785670199159230519⟩,⟨679843573967672739073947260577901655078,679843573967672739073947260577901655080⟩⟩
def K : DyadicBox := ⟨4246413312232408139073296333139799833183,4257841695314122755682118656382588385011⟩
def obs : Array DyadicBox := #[⟨554155442132024220426709391616088919,559091878149698735721958062232014255⟩,⟨2476040000866007303286727295384039706,2490942789628311234834146687757614949⟩,⟨4838448944815882269289467239496341984,4853728023495550572031586374500528861⟩,⟨3319190193667362924151706033100453070,3323323639083624542465825736486814446⟩,⟨379638293149642478059663430624791505,379831671735632419808747431921664870⟩,⟨132561099611796701950176672867065627,132647713942699687552701237536559404⟩,⟨25902669567296058533674966932982005,25946289523171423381687074343145148⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P337


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P338
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨320334528176570270446926274341634722924,320334528176570270446926274341634722925⟩,⟨864903226076739730206700940722413751894,864903226076739730206700940722413751899⟩,⟨708259641798396867958153992569354372384,708579976326573438228600918843696007111⟩,⟨640669056353140540893852548683269445848,640669056353140540893852548683269445850⟩⟩
def K : DyadicBox := ⟨3231930436330473147161209970663807868504,3239828207559651932405114443499789644753⟩
def obs : Array DyadicBox := #[⟨961274263793842887749962064125785707,968642035510938350562385956423604201⟩,⟨3350269376890727301855451237604825005,3366741344734057628033281430951044519⟩,⟨5303170616491565685604572634948807915,5316356960921387078253369714948411232⟩,⟨2792244031814883411091814647767034151,2795101778710757321722517978641192363⟩,⟨166020711824460642720789838211646034,166105180125573176227023413623714045⟩,⟨151870155423051164675362320864490307,152006085998205145325753602271425748⟩,⟨19096671884809974107957511065844443,19139231075356974979829490077946233⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P338


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P339
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨340213595846427923334918551849444746372,340213595846427923334918551849444746373⟩,⟨918576708785355393004280089993500815204,918576708785355393004280089993500815208⟩,⟨752212260416452138493504918139122334228,752552474012298566416839836690971778978⟩,⟨680427191692855846669837103698889492744,680427191692855846669837103698889492746⟩⟩
def K : DyadicBox := ⟨4264240989575152646335743949004098824864,4275733559669672788958094392662192349027⟩
def obs : Array DyadicBox := #[⟨549357943433759723380710373277865587,554262166364850091688584838285287486⟩,⟨2463732511835964640979443031474041460,2478604604474647094234689511449827169⟩,⟨4829982796345883201235859464356188463,4845289278306271519515154846276390173⟩,⟨3324462226878544361922431792153523056,3328615661696445477866006517991728685⟩,⟨384267472319292949181560655582575514,384463404193879927978841899857556792⟩,⟨132015401879549396007422413803661384,132101259410432843785071522740307746⟩,⟨26006001100234578423587500499631146,26049587443501427617859369985375329⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P339
