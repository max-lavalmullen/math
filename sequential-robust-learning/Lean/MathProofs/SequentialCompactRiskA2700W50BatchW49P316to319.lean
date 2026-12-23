import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P316
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨300609727220283091099966807229671688142,300609727220283091099966807229671688143⟩,⟨811646263494764345969910379520113557983,811646263494764345969910379520113557987⟩,⟨664648106884045914422026610784804102481,664948716611266197513126577592033774173⟩,⟨601219454440566182199933614459343376284,601219454440566182199933614459343376286⟩⟩
def K : DyadicBox := ⟨2495616983839805306051066818823436527225,2501130307182702856080812678152172165985⟩
def obs : Array DyadicBox := #[⟨1568383769915615214849555852202812460,1578590494044699071213405053496210205⟩,⟨4273149473085836142371215368107116169,4290110776819091332948957784740840445⟩,⟨5487799839975945571388650357396088955,5498561012869054724416551601084351149⟩,⟨1956234838257623247683532608001992430,1957961782364742346996176264266535000⟩,⟨160902226452324581990262622374582722,161008237656293996966106524392639404⟩,⟨141898484268823255980825688874528318,142069142737992057317533638100756309⟩,⟨13218796260057795468042677362222913,13255077529312390268678673616291437⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P316


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P317
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨319905177164957636392069241616493873924,319905177164957636392069241616493873925⟩,⟨863743978345385618258586952364533459594,863743978345385618258586952364533459599⟩,⟨707310346711721334062865093214067955245,707630251888886291699257162455684449123⟩,⟨639810354329915272784138483232987747848,639810354329915272784138483232987747850⟩⟩
def K : DyadicBox := ⟨3213231095989225418072735608137501715216,3221066261410689937292877327102142083690⟩
def obs : Array DyadicBox := #[⟨972246363034706056265050094351173244,979672703577825063028432183237496334⟩,⟨3370215264829524110280009683743762883,3386709897137416081793386817552809302⟩,⟨5310676371991005458168095764594937748,5323812396547199948331690688956334935⟩,⟨2776864538232108483338939004825774374,2779695831479781858982477651335114846⟩,⟨163745150017710037439433452864673316,163828707492403831371855836428158011⟩,⟨151921936237128552558687655358289778,152058839938717832358862755970463768⟩,⟨18955164241860425062104239394946488,18997632564015021568470064635859223⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P317


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P318
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨300317918357691537302021885669177769309,300317918357691537302021885669177769310⟩,⟨810858379565767150715459091306779977134,810858379565767150715459091306779977138⟩,⟨664002917488855988974770389214552047942,664303235407213680512072411100221225715⟩,⟨600635836715383074604043771338355538618,600635836715383074604043771338355538620⟩⟩
def K : DyadicBox := ⟨2486396288980900427686253091252344090778,2491880896357605588070191809706311914402⟩
def obs : Array DyadicBox := #[⟨1579016036576672876394387904019007782,1589266184520188606899083484553006471⟩,⟨4286657401231681669599084140876597367,4303617555314097968800148460955402614⟩,⟨5487695478387256839455448681168300244,5498419554823946432775381543738782781⟩,⟨1942522673692543030015194143545501356,1944234429564661630305188437033509068⟩,⟨162073105872660756208340967466759332,162180304077620253962873719405974823⟩,⟨141601775987293675548420917837432134,141772768665045116563123954723406371⟩,⟨13142598512518171348757088665708870,13178763178208884463262343519006600⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P318


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P319
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨320196986027549190190014163176987792756,320196986027549190190014163176987792757⟩,⟨864531862274382813513038240577867040441,864531862274382813513038240577867040445⟩,⟨707955536106911259510121314784320009783,708275733092938808700311328947496997579⟩,⟨640393972055098380380028326353975585512,640393972055098380380028326353975585514⟩⟩
def K : DyadicBox := ⟨3225925572775816930765246585343786625769,3233803228855029698159139691870230462385⟩
def obs : Array DyadicBox := #[⟨964778874739134537459837441534473984,972165388081638215644464775101875529⟩,⟨3356656747326259225081245888171187280,3373136033362452861504856404986380667⟩,⟨5305589579613921564265410569980082302,5318759820069808241443550375684574503⟩,⟨2787334154071934233171108103825515025,2790183418964102710091737772278621478⟩,⟨165280058156022404639626867651938300,165364227584626691911110083666484641⟩,⟨151888313473373133074599474729398698,152024556607402584721349365452215065⟩,⟨19051285825258137209071287637286711,19093816183348312168498080655495907⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P319
