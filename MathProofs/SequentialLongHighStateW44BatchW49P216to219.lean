import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P216
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨136358141125604809255302507429823105645,136358141125604809255302507429823105646⟩,⟨749969776190826450904163790864027081047,749969776190826450904163790864027081053⟩,⟨301487850028712233263473843927338886581,301624208169837838072729146434768709690⟩,⟨272716282251209618510605014859646211290,272716282251209618510605014859646211292⟩⟩
def K : DyadicBox := ⟨548792090927678770507137129717458833748,548987010368405679546945318435084031626⟩
def obs : Array DyadicBox := #[⟨3781920110623031962968855571488044613,3787990278589259127929901630845411373⟩,⟨3881728830876950013246018606580458844,3885748199822384960858415438699100165⟩,⟨3121556147001029672968272646238547386,3123066589028724726180864927880001940⟩,⟨1701580614483963468763356322857865366,1701775430816687896176603982056185421⟩,⟨610490519072370271374490526408725053,610595433959719556330131005129004003⟩,⟨144425199951975300394771242600570307,144470064727471881938557726311434222⟩,⟨22606606194312602211232610229305685,22614887134517284740479411901877153⟩,⟨2347062466837350278232167798171664,2347894065722222186439507744357419⟩,⟨162493554767798067779175671684750,162542481293715697890102707256636⟩,⟨7570878849911238856285434386206,7572647190360511147084674219817⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P216


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P217
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨149479047087983500053932162812862191977,149479047087983500053932162812862191978⟩,⟨822134758983909250296626895470742055873,822134758983909250296626895470742055879⟩,⟨330498173111531518619244011979238306461,330647652158619502119297944142051168656⟩,⟨298958094175967000107864325625724383954,298958094175967000107864325625724383956⟩⟩
def K : DyadicBox := ⟨594005117413252655740440960885667071722,594258660370385268390546759600069369854⟩
def obs : Array DyadicBox := #[⟨2593308800316554840089081317025587783,2598698625239930707340970929758654477⟩,⟨2997105866872290867945334952200380403,3001163698808127457410243129572482010⟩,⟨2681289187107776434047171222364508070,2683149010962435591031495233896287216⟩,⟨1569806341622443370045861292554357771,1570154987455108652605933722433188834⟩,⟨591374155699015975530660069353295933,591436022560087129192717572831251310⟩,⟨145332948446988227155463077572565886,145376172978167888401108360785855712⟩,⟨23504261024723444381823424811052870,23513327668690204939205504225997517⟩,⟨2505064624415868909688629215147430,2506027112149323105243254032114048⟩,⟨176530356280934034321012285465720,176587774899240676821315954263537⟩,⟨8304505905767849088798888199988,8306550135778717841058615657966⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P217


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P218
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨136159711099042552672699960768687240839,136159711099042552672699960768687240840⟩,⟨748878411044734039699849784227779824614,748878411044734039699849784227779824620⟩,⟨301049121239983083959339613259567489494,301185280951082126512012313220336176739⟩,⟨272319422198085105345399921537374481678,272319422198085105345399921537374481680⟩⟩
def K : DyadicBox := ⟨548166009322298073160007524564182907358,548360140052924158314459047269746015722⟩
def obs : Array DyadicBox := #[⟨3801592161460235458522120230921225594,3807668974372361569910271754017122703⟩,⟨3895552185549122572077195430715014003,3899569316617757080891277206836717460⟩,⟨3127880394519327241764652775167279202,3129385609109841070329990855732994261⟩,⟨1703245092066542915291243909655229374,1703438601166313331127691754021291909⟩,⟨610641088704110658837453520873123908,610746529850978773900361434098043093⟩,⟨144378109094416315692195114853617321,144422972625926930396132007915370426⟩,⟨22588549460419222398530627850548290,22596816835976706950068282469073887⟩,⟨2344342792559616092588392878537678,2345172478284326925729071699248552⟩,⟨162267514380054134855434400122319,162316323812452740377351537994358⟩,⟨7559435714234418040743213749321,7561200348629130596105735337329⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P218


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P219
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨149677477114545756636534709473998056783,149677477114545756636534709473998056784⟩,⟨823226124130001661500940902106989312306,823226124130001661500940902106989312312⟩,⟨330936901900260667923378242647009703547,331086579377375213680014777356483701607⟩,⟨299354954229091513273069418947996113566,299354954229091513273069418947996113568⟩⟩
def K : DyadicBox := ⟨594749912466920769603056601646477785540,595004447910297444980318789213033670091⟩
def obs : Array DyadicBox := #[⟨2577192192841724172259006139778481813,2582568517065227634523218237915845796⟩,⟨2984303391875087291106152363889058092,2988360079254001800043385527026759655⟩,⟨2674373819578522988171765687230575070,2676238826799118285719646263259053627⟩,⟨1567520746728068044833853346534957953,1567872518615575656639739921886668704⟩,⟨590955519762194489794819972423825127,591016698318344926074168951684208484⟩,⟨145313706042347322840448846125699586,145356877063410008887241657059235090⟩,⟨23513170028194094397536091127373584,23522246388378656078259603100234216⟩,⟨2507097586014025766878306707274751,2508062100490339522045549990048994⟩,⟨176727534949787129089199650342020,176785093984523008806842014078693⟩,⟨8315219984366836044853624556558,8317268906322198217347454133239⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P219
