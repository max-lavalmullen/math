import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P032
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨14706207829352406861994066236990145909,14706207829352406861994066236990145910⟩,⟨80884143061438237740967364303445802499,80884143061438237740967364303445802505⟩,⟨32515425510698171571868880449985212604,32530131718527523978730874516222202753⟩,⟨29412415658704813723988132473980291818,29412415658704813723988132473980291820⟩⟩
def K : DyadicBox := ⟨372334644111948817107839874470662774620,372336182067552907720097156041743218629⟩
def obs : Array DyadicBox := #[⟨3249028270514404229587735508062898175,3249074233913225008193638280650598122⟩,⟨2294365673539586719261945072732206186,2294448467899137214559313978240523385⟩,⟨1143990404251285381928992092727305878,1144058847780789934582530584027821167⟩,⟨402634309151817587336508932793400181,402667770070851196484312207142228242⟩,⟨99989016515253122594062968270678335,99999589260336720263778215667047184⟩,⟨17511643721278007662614306125045103,17513877623926627237120231102015866⟩,⟨2161623718570958050870989665594731,2161944585433998036206624876791456⟩,⟨187946045099886831450423304125949,187977661306052358071205548721056⟩,⟨11502529927360500552506662685446,11504678576227311119524715994628⟩,⟨495179406895351718681894957439,495280463029185506475977937772⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P032


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P033
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨26127676201160208753610886654822039465,26127676201160208753610886654822039466⟩,⟨143702219106381148144859876601521217057,143702219106381148144859876601521217063⟩,⟨57768292080765221554233670393811529257,57794419756966381762987281280466351299⟩,⟨52255352402320417507221773309644078930,52255352402320417507221773309644078932⟩⟩
def K : DyadicBox := ⟨376018343870885044249038462896339634228,376023246414753701207708914519988925989⟩
def obs : Array DyadicBox := #[⟨5507928708839044517658733716093241910,5508112946028578305011039872117092544⟩,⟨3903167028126832464520867226894808543,3903415745504245457401015864544362391⟩,⟨1959557117487404251221641701894250898,1959761754028775467278168419659761107⟩,⟨696592672170413872784196509525620022,696692007730319537953329925826874854⟩,⟨175205091470165570600317107717344863,175236182829115105109464959356096636⟩,⟨31149325701576429803474021201228088,31155817560615434070232044857606170⟩,⟨3910343740777275344799333433715211,3911263026763307075275121185038571⟩,⟨346211766290631860713534712821032,346300855864907551455052530198657⟩,⟨21593009042286289737422037824393,21598949907565084243875289704451⟩,⟨947587248481463376777602557019,947860774607141836728656615262⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P033


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P034
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨14208596206613703916643712219236792544,14208596206613703916643712219236792545⟩,⟨78147279136375371541540417205802358992,78147279136375371541540417205802358998⟩,⟨31415206212822899359699247716732548314,31429414809029513063615891428951785110⟩,⟨28417192413227407833287424438473585088,28417192413227407833287424438473585090⟩⟩
def K : DyadicBox := ⟨372221574249311861907585852033677389409,372223009450482271670650157320078199145⟩
def obs : Array DyadicBox := #[⟨3143610458154809309651689566116639554,3143652979641850750871020109326179642⟩,⟨2219699715943242608608283392628247610,2219777114991004338206641046179287821⟩,⟨1106540554897858315261649922639929852,1106604548805500655500460182452445366⟩,⟨389338655740569305612459024175489279,389369949027237899838385621149904870⟩,⟨96649902856301560045392598282012843,96659793940319492837055398458978067⟩,⟨16918887585957652742503554339467318,16920978320671808068612692751237925⟩,⟨2087312700915695594906182940743786,2087613152036604467018643948300228⟩,⟨181373465866447502006698526316320,181403087474542344510886339110654⟩,⟨11092818976116625310138829059303,11094833394866636008440279015035⟩,⟨477197848839969252012986660327,477292661805038583236365834973⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P034


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P035
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨26625287823898911698961240672575392830,26625287823898911698961240672575392831⟩,⟨146439083031444014344286823699164660565,146439083031444014344286823699164660571⟩,⟨58868511378640493766403303127064193547,58895136666464392678102264367736768943⟩,⟨53250575647797823397922481345150785660,53250575647797823397922481345150785662⟩⟩
def K : DyadicBox := ⟨376226761929186728166847449551043216695,376231855816131049751521495873481786961⟩
def obs : Array DyadicBox := #[⟨5597951094402655710668904022545524632,5598144673109000711900870621922204361⟩,⟨3967796727542768300320475062824426021,3968054257989219942518575621277231685⟩,⟨1992818099121194223939425023655828132,1993029937864929704690679298360678473⟩,⟨708829876696691289468337343877014224,708932672690133967418676322241677745⟩,⟨178412471450987005558777041008048526,178444630964476743885425953160929107⟩,⟨31745940375257111941301152462545561,31752651353382537296453115724344892⟩,⟨3988815940397904000368415161622004,3989765588361036722908788219906714⟩,⟨353485845445938928209349120781221,353577801895831090533998962390270⟩,⟨22066873073037788192375313260940,22072999346453794129701337178959⟩,⟨969231271499615185364667686845,969513035296332764345156146184⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P035
