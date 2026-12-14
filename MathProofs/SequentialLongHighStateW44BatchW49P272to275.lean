import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P272
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨178041743951402869324413877804238887408,178041743951402869324413877804238887409⟩,⟨979229591732715781284276327923313880744,979229591732715781284276327923313880750⟩,⟨393650295876551744076279083825172180058,393828337620503146945603497702976418949⟩,⟨356083487902805738648827755608477774816,356083487902805738648827755608477774818⟩⟩
def K : DyadicBox := ⟨723688073493263117321345396380337128583,724126336303123267321789544072014446488⟩
def obs : Array DyadicBox := #[⟨890656222526395842779727993466428106,893658792493054864682305991046727959⟩,⟨1420069156604869057003167540278945906,1423407799590226411476930288883040329⟩,⟨1672994505328050785283896182791281361,1675394052730587066250230424848543236⟩,⟨1183383470565453456513153116017929912,1184215800170751083296970191879143991⟩,⟨502264946135631673403119302886665272,502354681235956338993958847004716491⟩,⟨133873060703760786367323198891750000,133898352621494994087845898941379724⟩,⟨23290603132165677883799278302651873,23299887879887341348558584173757592⟩,⟨2664383984721530033559141983852523,2665618691453660647496886062750745⟩,⟨198761257084887592037931314964602,198842751674824875891249784262770⟩,⟨9689522989241006199937202263086,9692457559834091149060757099856⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P272


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P273
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨189463212323210671216030698222070780964,189463212323210671216030698222070780965⟩,⟨1042047667777658691688168840221389295302,1042047667777658691688168840221389295308⟩,⟨418903162446618794058643873768998496711,419092625658942004729859904467220567495⟩,⟨378926424646421342432061396444141561928,378926424646421342432061396444141561930⟩⟩
def K : DyadicBox := ⟨790736307421609637224733576801468783505,791278605926552233258028885527171943935⟩
def obs : Array DyadicBox := #[⟨525392923377509495014922560340072230,527482861467187934851008699134921534⟩,⟨967598493945520203552643495007418010,970382625163643165619809996297593079⟩,⟨1295619366838910575541845644701307305,1298027851182170901684532581407733559⟩,⟨1010749971629884211639340894683214219,1011755754129645485529553662189896150⟩,⟨456218106029243855846698105782821038,456374956931592925612654495872665189⟩,⟨125711657297476535706869379511709020,125725270045292091619196170534640026⟩,⟨22427609012415530009150213516733968,22436066655551535091825249355411138⟩,⟨2643297067971330479550322171789649,2644598741639883992825205395926322⟩,⟨203208564121494602382559826606658,203301393434705844442430536735921⟩,⟨10124154869323394447124550561696,10127597502066027139161050085549⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P273


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P274
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨177544132328664166379063523786485534043,177544132328664166379063523786485534044⟩,⟨976492727807652915084849380825670437236,976492727807652915084849380825670437242⟩,⟨392550076578676471864109451091919515768,392727620711005136030488514615706001306⟩,⟨355088264657328332758127047572971068086,355088264657328332758127047572971068088⟩⟩
def K : DyadicBox := ⟨720990059384245927470581399692246600479,721424250282057630058130083796246403220⟩
def obs : Array DyadicBox := #[⟨910162894563151637809758906543543973,913208130524729529685931331038200726⟩,⟨1442262238772700215941979579515791572,1445622366804388294995613115065248932⟩,⟨1690070013969854953191661077110355825,1692465777346649375948656499493744301⟩,⟨1190783566910929005641938609621513673,1191607694147523905514320077631882708⟩,⟨504183430550835928653307563061870813,504270785603347848190413283721975328⟩,⟨134195907067475081940032313535351401,134221688246424846234652546921426981⟩,⟨23319260773871098869617143218268209,23328567873145499968616114974738197⟩,⟨2664141666521432006151328959915336,2665372569787944979998736696217283⟩,⟨198500321758091885988226279831600,198581336341348308408368616066251⟩,⟨9668708941659294108179354703684,9671623620423541135584552612000⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P274


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P275
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨189960823945949374161381052239824134329,189960823945949374161381052239824134330⟩,⟨1044784531702721557887595787319032738809,1044784531702721557887595787319032738815⟩,⟨420003381744494066270813506502251161001,420193342568440015644974887554490985139⟩,⟨379921647891898748322762104479648268658,379921647891898748322762104479648268660⟩⟩
def K : DyadicBox := ⟨793894083752792642035620291442664443257,794441412642153007432028867496008067052⟩
def obs : Array DyadicBox := #[⟨512763933936102418156357701749730164,514817701943333771959492019928529021⟩,⟨950372440571377934018832132829527804,953130328400566053339744789927915500⟩,⟨1279941164646085845735728340064820041,1282346483879068957687151643768046664⟩,⟨1003150954738994229109062097649592398,1004163460245420186355718879196276943⟩,⟨454139007106192551031742795242767812,454299058260288880747024917293674156⟩,⟨125329512004854004013973140799552644,125342771053923618322809948423041307⟩,⟨22381933956159582103378994319673133,22390341607085092614202253550318446⟩,⟨2641219140147274833797448650510930,2642522667754671986466822557149309⟩,⟨203330880761521613365781868883473,203424210485408152875521372306493⟩,⟨10141031244417101227980018073765,10144498344327827712434815944271⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P275
