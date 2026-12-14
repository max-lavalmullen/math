import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P324
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨326533897529121179834545316281235773210,326533897529121179834545316281235773211⟩,⟨587761015552418123702181569306224391777,587761015552418123702181569306224391780⟩,⟨721966447436886928614179694297812294567,722292981334416049794014239614093530344⟩,⟨653067795058242359669090632562471546420,653067795058242359669090632562471546422⟩⟩
def K : DyadicBox := ⟨3517430007841150502945817337649414069998,3526295514077475345503941591488046967718⟩
def obs : Array DyadicBox := #[⟨10166046781738613018915134116895288348,10210716049316129200269287029041060819⟩,⟨11336794697733465789697845159160331656,11359240334567964190982347749268447475⟩,⟨2898792482377120898733186970908818725,2901580187354631663575418634687666641⟩,⟨649600134081523083026796676330267561,650162055502278400929599185618504193⟩,⟨642166094175375977156524270604809888,643164247958840848525438648496061485⟩,⟨84970376829203889576538397267481914,85258438340665272779548914457140912⟩,⟨3440099354946034918653496369906717,3461106686212820313677550309402626⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P324


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P325
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨334014226493877013947299509909843696086,334014226493877013947299509909843696087⟩,⟨601225607688978625105139117837718652954,601225607688978625105139117837718652957⟩,⟨738505454777962077837479216410664412045,738839469004455954851426515920574255745⟩,⟨668028452987754027894599019819687392172,668028452987754027894599019819687392174⟩⟩
def K : DyadicBox := ⟨3904121857431631534179253478682179237200,3914331378508407026102580934607019833327⟩
def obs : Array DyadicBox := #[⟨9879227969946703820779867842761527350,9924824707239678803501784899624126547⟩,⟨11956691264797664636423893851982679145,11981016751890186315018600495620789585⟩,⟨3561021813449546071754583615525231771,3564367373825606305437931340012552721⟩,⟨576465450299865797061409982206495073,576923005929252073526442276909744881⟩,⟨680338568395859637428388375704515823,681310507763555291891118378182721061⟩,⟨96568496744910899842429825772915703,96880466636157517704163509393489155⟩,⟨4048812629057955918644184759106247,4073306961710738482982173565036542⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P325


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P326
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨325161149287804063585729048881480610310,325161149287804063585729048881480610311⟩,⟨585290068718047314454312287986665098557,585290068718047314454312287986665098560⟩,⟨718931301075334784588046927076953629395,719256462224622588651632656125835110009⟩,⟨650322298575608127171458097762961220620,650322298575608127171458097762961220622⟩⟩
def K : DyadicBox := ⟨3451628608261092664671176935376372329978,3460269142296400070854436625351144024813⟩
def obs : Array DyadicBox := #[⟨10214658519949900404119325418339645488,10259140355649666212294208628553644639⟩,⟨11216692957649654889995572598514247782,11238802825287705356830629889109488326⟩,⟨2785126770834589111417722910459176443,2787819155095935730073265893382782150⟩,⟨663024454880217603470005159831906278,663606748451075021349977003018185746⟩,⟨634791974582055624824574710821036360,635793384780275659501548904868809863⟩,⟨82969253424247818048652921947437544,83252830944095288257876693988528502⟩,⟨3340128097296600742912636959964592,3360551100768301232854988809905137⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P326


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P327
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨335386974735194130196115777309598858986,335386974735194130196115777309598858987⟩,⟨603696554523349434353008399157277946174,603696554523349434353008399157277946177⟩,⟨741540601139514221863611983631523077217,741875988114249415993808099408832676080⟩,⟨670773949470388260392231554619197717972,670773949470388260392231554619197717974⟩⟩
def K : DyadicBox := ⟨3980591361199803871851957629687174425934,3991070898798060261901579552912544271100⟩
def obs : Array DyadicBox := #[⟨9822865731984013136937800912516723845,9868615207239038829200163697269870600⟩,⟨12063824786255577541855721354082767793,12088504323269643386035046564217203858⟩,⟨3689917839245984554192699296798297670,3693372585403321614806388556953398846⟩,⟨563390653035092212288210095085850021,563830508601231945087983668045094421⟩,⟨686907285611204085190687569311194366,687872886560107892293000137836071532⟩,⟨98823679681973746241411397746536583,99139894310223761056920400810125832⟩,⟨4173207541922612999614633980200738,4198399679544347243165165498313393⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P327
