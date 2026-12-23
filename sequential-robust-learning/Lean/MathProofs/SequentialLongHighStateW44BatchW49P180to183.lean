import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P180
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨128786486915085982288650326803262917223,128786486915085982288650326803262917224⟩,⟨708325678032972902587576797417946044726,708325678032972902587576797417946044732⟩,⟨284746922569255106840205872562014309979,284875709056170192822494522888817572900⟩,⟨257572973830171964577300653606525834446,257572973830171964577300653606525834448⟩⟩
def K : DyadicBox := ⟨526021188489189728203754289277851486298,526187844381501457359149379410412574747⟩
def obs : Array DyadicBox := #[⟨4561135461313011977807663916721649485,4567372123708062714803245126282201298⟩,⟨4413605367606094436175760155341130677,4417506752187112702503468656172953565⟩,⟨3353202160533874729541014064315922780,3354518566552723134070927699831672761⟩,⟨1757081462957922243686748662046012999,1757243702705194134592120603334695308⟩,⟨613090927743889093063667814690754847,613213308751640685014438973882352628⟩,⟨141928621241550656686777012127239683,141972983092277627556860112523031177⟩,⟨21830112779232298467786803834720240,21837854433595220471769849430947177⟩,⟨2237144608809898945143635064861047,2237905021413475939735454005552350⟩,⟨153617330738651897064824001218968,153662004410765358406905583522437⟩,⟨7127798377432664722090040311972,7129433531221462920558527869178⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P180


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P181
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨129828111944827249943514374844880923483,129828111944827249943514374844880923484⟩,⟨714054615696549874689329061646845079156,714054615696549874689329061646845079162⟩,⟨287049955510013049625110282782031721820,287179783621957876875053797156876602747⟩,⟨259656223889654499887028749689761846966,259656223889654499887028749689761846968⟩⟩
def K : DyadicBox := ⟨529020845789199452312678055784917110548,529191174644378513508998877159393631561⟩
def obs : Array DyadicBox := #[⟨4450800333408782104825119497429576455,4457024924911613981248150713299270787⟩,⟨4340114100296809279439929798832459109,4344035595761782341090050615932855996⟩,⟨3322615214005852986764500274941418400,3323957525778067778269583412223560993⟩,⟨1750458641680479794584240061831923598,1750623240605777791696865899562611879⟩,⟨613121648696764921668541094861683823,613241938959974482816610750498811058⟩,⟨142356545836096303566542658965664546,142401028657354495134334626942337448⟩,⟨21947292682739901796427148465781310,21955110718194321924096023251581160⟩,⟨2252983917873405725157023991864469,2253753892689976137207220174230117⟩,⟨154867652216671668665499411945538,154912885703223212970428799982015⟩,⟨7189505910210355151994496244424,7191158440723222354295013535327⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P181


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P182
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨127757069258405025315070959290783926384,127757069258405025315070959290783926385⟩,⟨702663880921227639232890276099311595112,702663880921227639232890276099311595118⟩,⟨282470880130333510971621890991923261234,282598637199591915996936961951214045164⟩,⟨255514138516810050630141918581567852768,255514138516810050630141918581567852770⟩⟩
def K : DyadicBox := ⟨523096937850396121360286233973991938126,523260028027953724568286563711336798349⟩
def obs : Array DyadicBox := #[⟨4671002831006054060832741700047155200,4677247959787446393913467108498157013⟩,⟨4486238613615528368235591560284389438,4490118945983717527488216857634465517⟩,⟨3382985384333917629281898127353738674,3384276482271684837229983275823222801⟩,⟨1763294520096885357826264266975219189,1763455912702414434673509385629170362⟩,⟨612937125973014840491466425585580810,613061478643072376202624680272071656⟩,⟨141479663828201461085292615124256837,141523891478950223316372431328526271⟩,⟨21711192169523885743583472505687106,21718857830655036187639194771575452⟩,⟨2221278547375141797654698409082986,2222029585398934521167501735735888⟩,⟨152373059020953857868639728680960,152417186934234941679875073189084⟩,⟨7066590410083866163911883312157,7068208663606678698556203966610⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P182


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P183
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨130857529601508206917093742357359914321,130857529601508206917093742357359914322⟩,⟨719716412808295138044015582965479528765,719716412808295138044015582965479528771⟩,⟨289325997948934645493694264352122770563,289456855478536153700611358094480130481⟩,⟨261715059203016413834187484714719828642,261715059203016413834187484714719828644⟩⟩
def K : DyadicBox := ⟨532026096890326542597472076508760815642,532200121008784048648801701224783060776⟩
def obs : Array DyadicBox := #[⟨4342643854569048997314937220848415657,4348853071009627153318106812841393010⟩,⟨4267523912663330342047376277618920861,4271464092104458249505846913195061786⟩,⟨3291957442257666398575458384956294722,3293325634753973434903024047553362041⟩,⟨1743586925452567851153993927152481196,1743753961230982022350886927894235224⟩,⟨613029040673671098412118968170436447,613147168851002734902822564006427121⟩,⟨142753229933722960720126674839022025,142797817089879416750887935673515043⟩,⟨22059936400660511915155892199402224,22067829352762222322148511199107082⟩,⟨2268420690111144108721932084104911,2269200189674972542854978893913434⟩,⟨156094520347007146735093069555782,156140314733820568119825568874544⟩,⟨7250262247563949567023036195350,7251932232321312488073826874893⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P183
