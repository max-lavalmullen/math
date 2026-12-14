import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P276
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨177192025156117424870907460321635291020,177192025156117424870907460321635291021⟩,⟨974556138358645836789991031768994100610,974556138358645836789991031768994100616⟩,⟨391771567620175626389576394771135628445,391948759645331743814447302231457263739⟩,⟨354384050312234849741814920643270582040,354384050312234849741814920643270582042⟩⟩
def K : DyadicBox := ⟨719091580395511831159707710351261461801,719522911541769123613146257076480838282⟩
def obs : Array DyadicBox := #[⟨924161537300331390614758984041083629,927237068929206765183643273819996059⟩,⟨1458089541702893830913655085945656320,1461464711438173873667703710675705349⟩,⟨1702177995795723479383174817377840403,1704570921577761128442547251101357098⟩,⟨1196011501715704721661015149011634357,1196829801606028883505587462089853776⟩,⟨505535680283869571526807351064934617,505621355927429626945037300974534144⟩,⟨134422381507093297878845378138442617,134448505333431481715454107622123393⟩,⟨23339049747803335230082191985773489,23348371996779126054368210028135341⟩,⟨2663912100636551486183397723052480,2665140276549084695527267146613072⟩,⟨198312512581269268362576783177246,198393188506631290940207501636756⟩,⟨9653894769287510373029368601818,9656795480682174407442744061394⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P276


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P277
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨190312931118496115669537115704674377352,190312931118496115669537115704674377353⟩,⟨1046721121151728636182454136375709075436,1046721121151728636182454136375709075442⟩,⟨420781890702994911745346562823035048325,420972203634113407861016099938739722706⟩,⟨380625862236992231339074231409348754704,380625862236992231339074231409348754706⟩⟩
def K : DyadicBox := ⟨796141152132240214136940160237826391697,796692067569120014280970187167862704993⟩
def obs : Array DyadicBox := #[⟨503977570776312315041914049689634375,506005953493877661039942676212158783⟩,⟨938308078124264670938770083353040936,941047323271394649923908573156177752⟩,⟨1268892171490102003882327380022025178,1271295067414526564498809648897796199⟩,⟨997772171900878087599792639207064783,998789382900969018464090218929031705⟩,⟨452664787130375005983889134828438610,452827105248902277978739726452449975⟩,⟨125058070603732994658400839554647741,125071077455961386934024877517020304⟩,⟨22349254994823589742642743661256862,22357626565093468868052865558924109⟩,⟨2639691031316201274492681579002496,2640995808165825385295000391948038⟩,⟨203413620320656232247984361323190,203507304031596866656387249710976⟩,⟨10152859307203147407217124838796,10156343840981161322498407257315⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P277


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P278
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨176993595129555168288304913660499426214,176993595129555168288304913660499426215⟩,⟨973464773212553425585677025132746844177,973464773212553425585677025132746844183⟩,⟨391332838831446477085442164103364231359,391509832426576032253730469017024730788⟩,⟨353987190259110336576609827320998852428,353987190259110336576609827320998852430⟩⟩
def K : DyadicBox := ⟨718025551427005333944194604520639272881,718455278763399125829629514409445714577⟩
def obs : Array DyadicBox := #[⟨932122400943229096755574496298993855,935215042722395047579412208769500070⟩,⟨1467054071007340233046562228224477366,1470437658012221278858892488060662739⟩,⟨1709010536733919844236583431422494831,1711401805391184128987855437908607004⟩,⟨1198954591064015724833827096773733997,1199769598687162680824683674088257365⟩,⟨506295790601734021966717934061401521,506380521569967725093595340119736245⟩,⟨134549281887652319240517841629788744,134575597509852813001324631832665488⟩,⟨23350022259102256505193251063671740,23359352803519215572532055497235169⟩,⟨2663761543693174501539060860217830,2664988169703607102678468251712529⟩,⟨198205520967515106854964472100273,198286006411754331550127686016663⟩,⟨9645514987826779326824238164817,9648407867153720215351167536204⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P278


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P279
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨190511361145058372252139662365810242158,190511361145058372252139662365810242159⟩,⟨1047812486297821047386768143011956331869,1047812486297821047386768143011956331875⟩,⟨421220619491724061049480793490806445411,421411130852869119421732933153172255656⟩,⟨381022722290116744504279324731620484316,381022722290116744504279324731620484318⟩⟩
def K : DyadicBox := ⟨797412127501870330128462598616200237831,797965074089316701324897661415992059056⟩
def obs : Array DyadicBox := #[⟨499080222191516545128194831933744525,501094375776923006702919491447263549⟩,⟨931554676106163433198181317034755544,934283389577734607715335963520229320⟩,⟨1262682064001261815172787902097815364,1265083527179298555837697457624090821⟩,⟨994740383309793935294485364015078170,995760226923010704231448890117569037⟩,⟨451832888174147800766639034190855312,451996484692496372939873396475813882⟩,⟨124904707311388304605808418647913030,124917616032325151327118814719633422⟩,⟨22330709100620686471742389230154316,22339060079970734789147912373967357⟩,⟨2638808810460682013683627230402232,2640114268190220128873588432446596⟩,⟨203458850523341705015239567221454,203552733671158558566620584763309⟩,⟨10159483227639228512870045549714,10162977630537266980733029179118⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P279
