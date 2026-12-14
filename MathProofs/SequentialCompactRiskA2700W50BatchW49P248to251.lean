import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P248
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨243841803560502004570006561702696391033,243841803560502004570006561702696391034⟩,⟨658372869613355412339017716597280255788,658372869613355412339017716597280255793⟩,⟨539134227672269932104284507924661720573,539378069475830434108854514486364416968⟩,⟨487683607121004009140013123405392782066,487683607121004009140013123405392782068⟩⟩
def K : DyadicBox := ⟨1299670315437911423980584639840572629594,1301772891414244958400271860877225466379⟩
def obs : Array DyadicBox := #[⟨4506135353486015708831174933394290437,4523338596154227357474723152598843020⟩,⟨6134803736268705149925528954013836022,6148007437507737557303842528853570259⟩,⟨3322097365395375371266989849727430297,3325924049799278333135046077701631563⟩,⟨220819074019498270769388302335129463,220997373794868256769319107590206538⟩,⟨370552619149300550166243127529641509,370973617568952651409833281539447350⟩,⟨68089360324578290673099832113373041,68232253630901263628398298536934556⟩,⟨4132191654227385246271471058110610,4147030568498017067433393244028448⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P248


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P249
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨256573441911466324052603155108727449342,256573441911466324052603155108727449343⟩,⟨692748293160959074942028518793564113223,692748293160959074942028518793564113227⟩,⟨567283880066252042480305575945396390494,567540453508163508804358179100505117947⟩,⟨513146883822932648105206310217454898684,513146883822932648105206310217454898686⟩⟩
def K : DyadicBox := ⟨1486759017542320829051309783152615400431,1489345475274513877449316018226110485217⟩
def obs : Array DyadicBox := #[⟨3719182107752898449143802055342562828,3735299399959398208010713911366342363⟩,⟨5936368350342483761336214181491097763,5950883618478238451103425538527466801⟩,⟨4171871208132766661544379098006207784,4177097199034182287624688024511427578⟩,⟨337479657194474053848288398050391494,337734789415317643930674888803250063⟩,⟨365648189077112358289673103027874108,366020345584074571963875824143779159⟩,⟨83316947126362552156453266336156050,83477703926158807739041703199227730⟩,⟨5321529768444707374706148709700403,5340151139483694151160461955003617⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P249


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P250
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨242738105452487795029049759857042463344,242738105452487795029049759857042463345⟩,⟨655392884721717046578434351614014651028,655392884721717046578434351614014651033⟩,⟨536693951155450514809229019043920886453,536936689260903002604258068803777928920⟩,⟨485476210904975590058099519714084926688,485476210904975590058099519714084926690⟩⟩
def K : DyadicBox := ⟨1285020001217283332667137263500629544519,1287085674793450275857247520354140633868⟩
def obs : Array DyadicBox := #[⟨4576109500898947560989882028072514835,4593386350831611565098710835450002722⟩,⟨6142478220456063108265978551578521288,6155561073744325370043082727030667921⟩,⟨3243240791244767576192754593991941691,3246955269812264896547946286631377152⟩,⟨218082883282027486272254874814423494,218260763504607983550171336694942880⟩,⟨369721027178408666883193013457825044,370144915963287934795027865331916490⟩,⟨66881872690165655584546204822478693,67023112369790884765401675575599368⟩,⟨4045335205342529317650409025693008,4059884064153667124990006870117654⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P250


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P251
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨257677140019480533593559956954381377032,257677140019480533593559956954381377033⟩,⟨695728278052597440702611883776829717986,695728278052597440702611883776829717990⟩,⟨569724156583071459775361064826137224617,569981833723090940308954624783091605998⟩,⟨515354280038961067187119913908762754064,515354280038961067187119913908762754066⟩⟩
def K : DyadicBox := ⟨1504679038491182097212382680531345939483,1507313010327380902334854078692674849469⟩
def obs : Array DyadicBox := #[⟨3653356638292150416724275721029720111,3669360885775034182373810519041375975⟩,⟨5910614283652864231741641111255250426,5925234682248116663676822922995442205⟩,⟨4238189222276428700049127369888391680,4243544181932032074208362192955605700⟩,⟨355802718346613794798208413973817921,356071457859900142836427378264039563⟩,⟨363811415564245063974854317750244693,364178058109542439949973647462642083⟩,⟨84741705813344815827644134865060054,84903851993996602475614537445257744⟩,⟨5442648161612008300511406778968810,5461635683118971484764588746352895⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P251
