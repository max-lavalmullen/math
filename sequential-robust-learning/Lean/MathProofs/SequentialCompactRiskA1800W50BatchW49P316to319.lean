import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P316
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨300609727220283091099966807229671688142,300609727220283091099966807229671688143⟩,⟨541097508996509563979940253013409038654,541097508996509563979940253013409038658⟩,⟨664648106884045914422026610784804102481,664948716611266197513126577592033774173⟩,⟨601219454440566182199933614459343376284,601219454440566182199933614459343376286⟩⟩
def K : DyadicBox := ⟨2495616983839805306051066818823436527225,2501130307182702856080812678152172165985⟩
def obs : Array DyadicBox := #[⟨10821145017427776851277465366650228885,10861424978113586314620199761897936493⟩,⟨8810143107564810374009198008625202388,8826757273584522907948961537503763216⟩,⟨1214121885017557117207176576593476559,1215509542506833799246929546703876794⟩,⟨858843299519168879283096221371171163,859810084405738850519056756709049470⟩,⟨494192623835307300075812576709723983,495173434831692352303521171914697125⟩,⟨53600437096860512889421575917365876,53805313618965546305108993526892792⟩,⟨2027341566134330511790954785357798,2039777777149496645951677012284543⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P316


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P317
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨319905177164957636392069241616493873924,319905177164957636392069241616493873925⟩,⟨575829318896923745505724634909688973062,575829318896923745505724634909688973066⟩,⟨707310346711721334062865093214067955245,707630251888886291699257162455684449123⟩,⟨639810354329915272784138483232987747848,639810354329915272784138483232987747850⟩⟩
def K : DyadicBox := ⟨3213231095989225418072735608137501715216,3221066261410689937292877327102142083690⟩
def obs : Array DyadicBox := #[⟨10388051458656614282853314074730727007,10431767326853280409070633040591662131⟩,⟨10740049733857392474704614043548909373,10760901000876638162758183157612550040⟩,⟨2374083262718234041105881817923535856,2376431775426755147869706085783990743⟩,⟨713215069203199863324571732900376842,713877881333790226336076486348705385⟩,⟨605759960603619065127412999421805528,606769353570127594412625920118170079⟩,⟨75670519396855191436352389012400652,75936822724869706372064543815909341⟩,⟨2987482340784306751069592328744121,3005817483948194572190321452201085⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P317


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P318
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨300317918357691537302021885669177769309,300317918357691537302021885669177769310⟩,⟨540572253043844767143639394204519984755,540572253043844767143639394204519984759⟩,⟨664002917488855988974770389214552047942,664303235407213680512072411100221225715⟩,⟨600635836715383074604043771338355538618,600635836715383074604043771338355538620⟩⟩
def K : DyadicBox := ⟨2486396288980900427686253091252344090778,2491880896357605588070191809706311914402⟩
def obs : Array DyadicBox := #[⟨10824893349248053128106408544138162485,10865114269484901125698349693575173966⟩,⟨8779460109660513370077674556546742733,8796015025693121942196588477293854024⟩,⟨1200845768943157711112489952128506915,1202222624256205193017856855181560545⟩,⟨860397735071184589155155096851754382,861368921646473546520290192798430022⟩,⟨492505903896394829637150059941066629,493485650555873954768114800488456339⟩,⟨53320050552497353735664369485931109,53524053602841924672348424250450190⟩,⟨2016100173146207562216699690728534,2028465435622136920862644621036784⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P318


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P319
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨320196986027549190190014163176987792756,320196986027549190190014163176987792757⟩,⟨576354574849588542342025493718578026960,576354574849588542342025493718578026963⟩,⟨707955536106911259510121314784320009783,708275733092938808700311328947496997579⟩,⟨640393972055098380380028326353975585512,640393972055098380380028326353975585514⟩⟩
def K : DyadicBox := ⟨3225925572775816930765246585343786625769,3233803228855029698159139691870230462385⟩
def obs : Array DyadicBox := #[⟨10378976747733514523050785315886315335,10422737129683731255405292060290969370⟩,⟨10767181007583199264900837919282337699,10788101017718995243398065200732993034⟩,⟨2395875470970276922388278457186637345,2398242183840461726765574856480305900⟩,⟨710499002102594610461785845117183317,711157258205494251125473744063349854⟩,⟨607400293834195050837678106770159291,608409429394851492172392784844582377⟩,⟨76060734967145850878342530525967377,76327998804512549457629982810577249⟩,⟨3005870317929983556088143135432350,3024315361176654373112784820448375⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P319
