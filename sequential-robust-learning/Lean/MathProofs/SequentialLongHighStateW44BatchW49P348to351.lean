import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P348
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨233868899805329055800279383444187188194,233868899805329055800279383444187188195⟩,⟨1286278948929309806901536608943029535067,1286278948929309806901536608943029535073⟩,⟨517084137469582542374417716795097873096,517318006369387871430217996178542060288⟩,⟨467737799610658111600558766888374376388,467737799610658111600558766888374376390⟩⟩
def K : DyadicBox := ⟨1175889131496469988601522548210605321529,1177118115495437833276580661974771080442⟩
def obs : Array DyadicBox := #[⟨38925470714970994321953174183258032,39185391831996526869793164273760108⟩,⟨124431154050026489932994237133558072,125113846007821611579568755955463095⟩,⟨288541759217005531621239368084664230,289763347841558204254860507339735816⟩,⟨379827501641027746564861603598065727,380915786906881405890272677261009736⟩,⟨257343833015603039966317678964603407,257749338813326675366505061227343261⟩,⟨88778204161755944470776053460580838,88831891511752818895006040378351748⟩,⟨17253028783021236801488408239934068,17254900814043923809382246437267611⟩,⟨2167383666824705895361453261102341,2168314777038667555135594979407926⟩,⟨186888969652535329837976249962157,187008583400097013305234289737796⟩,⟨10619636230204972019076487200825,10625886132471907740604912418305⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P348


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P349
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨242526413883984793048445066960288307844,242526413883984793048445066960288307845⟩,⟨1333895276361916361766447868281585693142,1333895276361916361766447868281585693148⟩,⟨536225901097490377430112043049197448642,536468427511374362223160488116157736954⟩,⟨485052827767969586096890133920576615688,485052827767969586096890133920576615690⟩⟩
def K : DyadicBox := ⟨1282853250090846925510771915665972302666,1284295189741178751331853173888628284247⟩
def obs : Array DyadicBox := #[⟨21260739296633057328488071375020170,21414899392302666156907329813586322⟩,⟨74916293112812583808073278910664032,75370730031893682501025583243168319⟩,⟨192987451968337715083762810997143856,193915297313341224890106915006353362⟩,⟨286182953733077668410414330799130259,287150136356578220537230187877023918⟩,⟨217396526991022081532144431060797466,217821869332572963700884206792285961⟩,⟨81177983927834523751868907834500294,81245523298299965911494124372110728⟩,⟨16261040463687583151596237244457652,16263621150169759278727200936778926⟩,⟨2044841632081017718758461935822852,2045579149219309864672755489349977⟩,⟨177855428715397644980590592571269,177970465097497507677237998556008⟩,⟨10402693673932834202861975445769,10409471628118730322177561229344⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P349


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P350
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨233118385091879393312428758189142517365,233118385091879393312428758189142517366⟩,⟨1282151118005336663218358170040283845507,1282151118005336663218358170040283845513⟩,⟨515424749438145338613779984356194105893,515657867823237218007092413114383248414⟩,⟨466236770183758786624857516378285034730,466236770183758786624857516378285034732⟩⟩
def K : DyadicBox := ⟨1167221634317775802950110376450074932281,1168433738175948742079441161244082116723⟩
def obs : Array DyadicBox := #[⟨40962077775277763106000162376260408,41233587394660055824140048703702450⟩,⟨129814885449110801591869432735359960,130520693203932040208119247200287085⟩,⟨298251572445206761997600417009765039,299499820665096917235205734720816090⟩,⟨388617184527764165665571535087691372,389714199387716527587135197408107125⟩,⟨260829591950549263299487038764292750,261232646722445003507425791308016818⟩,⟨89426841218118958942639749039430524,89479316559183219364083941339367798⟩,⟨17341325463783556406593624858335526,17343192885573457586966763385533693⟩,⟨2178118323332053060305372782187377,2179064888511730995828554742157530⟩,⟨187606013587208636935551362531822,187725812016936374935600072431827⟩,⟨10632850104616701266583261768209,10639050197042382287072620315789⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P350


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P351
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨243276928597434455536295692215332978673,243276928597434455536295692215332978674⟩,⟨1338023107285889505449626307184331382701,1338023107285889505449626307184331382707⟩,⟨537885289128927581190749775488101215845,538128566057525015646286071180316548828⟩,⟨486553857194868911072591384430665957346,486553857194868911072591384430665957348⟩⟩
def K : DyadicBox := ⟨1292764709670310394845554591772850408115,1294226802219295363054279998601053982658⟩
def obs : Array DyadicBox := #[⟨20146272180624587059506060315880370,20293365599355718326020572958798623⟩,⟨71577123736034185854574746098461963,72014951235214931053669698075184918⟩,⟨186044294543906175491965447583877468,186948246040066406832626720310979584⟩,⟨278768928861919575511076714654981677,279724094750307152088880370532546288⟩,⟨213973658444975099442188187810741928,214399928381450117902989975660705487⟩,⟨80507026255896188567348476759126885,80575745356677153304164850272438503⟩,⟨16177274126381425428988054051108627,16179964173640676238323798884427077⟩,⟨2034446765799122686531034396089962,2035166394417595690440534704001294⟩,⟨177016965065927028371639406792905,177131389302355108344315563491505⟩,⟨10378262221309532728028852186711,10385080538908186191957612657301⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P351
