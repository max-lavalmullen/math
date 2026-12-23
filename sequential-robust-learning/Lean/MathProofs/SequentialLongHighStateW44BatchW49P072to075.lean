import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P072
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨41928797183027483939064034831531602825,41928797183027483939064034831531602826⟩,⟨230608384506651161664852191573423815537,230608384506651161664852191573423815543⟩,⟨92704570571673766989270581012516373846,92746499368856794473209645047347905452⟩,⟨83857594366054967878128069663063205650,83857594366054967878128069663063205652⟩⟩
def K : DyadicBox := ⟨384651578388635898094887100944776769657,384664493783004135009509133047960481136⟩
def obs : Array DyadicBox := #[⟨7918587911074576326143876073918932713,7919267818593563930500575075173522769⟩,⟨5666614870588065849476136572241994448,5667181906277073860553208865948581565⟩,⟨2898046536162762671890826326913523159,2898506272812444861641697961292512716⟩,⟨1056764530873880985045136228028777878,1056985623739370381388001094547262001⟩,⟨273918650159279783495583361741168489,273986965045105336009605432423746167⟩,⟨50303611320825090554326279099773682,50317638860378514944589306325947624⟩,⟨6523948352052976873403174569412509,6525893715714568879033734383179241⟩,⟨595789975182596114797570759846058,595973799175174730399798533506422⟩,⟨38218637793822390508652944443997,38230535272562901326431961430458⟩,⟨1718656510731540766219342435295,1719185683521420072507152981144⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P072


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P073
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨53350265554835285830680855249363496382,53350265554835285830680855249363496383⟩,⟨293426460551594072068744703871499230101,293426460551594072068744703871499230107⟩,⟨117957437141740816971635370956342690500,118010787407295652257466051811592054000⟩,⟨106700531109670571661361710498726992764,106700531109670571661361710498726992766⟩⟩
def K : DyadicBox := ⟨393589844232993320547865803300688772002,393611240446009444937286463144968465017⟩
def obs : Array DyadicBox := #[⟨8993740785051722010953055111163976616,8995059617053265239563603831444369192⟩,⟨6514746356206195382337335822482163725,6515611529849875788976799799479399401⟩,⟨3405875124421024150091820234136494530,3406512849313020010001079690010459670⟩,⟨1277314803116555313674936768762025547,1277621995564242612648655946533450306⟩,⟨341235412359253598065059191674494071,341330334378744450126486163924089484⟩,⟨64508422523101296184774702524775554,64527856600099705558455307185242905⟩,⟨8582297364111387661377465342580496,8584973458271830589837013211678798⟩,⟨800258284212093830215164570303796,800508095418072797811745981278954⟩,⟨52151093271257523379280603679376,52166976444563034738920888616866⟩,⟨2370938248020364542629833318322,2371628268946188483492869946986⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P073


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P074
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨41431185560288780993713680813778249461,41431185560288780993713680813778249462⟩,⟨227871520581588295465425244475780372035,227871520581588295465425244475780372041⟩,⟨91604351273798494777100948279263709558,91645782459358783558094661960077487810⟩,⟨82862371120577561987427361627556498922,82862371120577561987427361627556498924⟩⟩
def K : DyadicBox := ⟨384314916368542268161246416503502522940,384327515979510303832422571295291458421⟩
def obs : Array DyadicBox := #[⟨7858215720673577949899278114100770598,7858873140623421372923055840781306054⟩,⟨5621051942179234977296253167735731387,5621607744959657407255397612999793522⟩,⟨2872509571888317449924417773413049329,2872960964843022560731883114627201014⟩,⟨1046371947034315304778888379871782207,1046589063620661394133161240378841873⟩,⟨270909107413100051684183464280354330,270976211181493750370009948737001761⟩,⟨49692140524029766416022897760009948,49705924621486990776093173015431311⟩,⟨6437511083387608418690811520724184,6439423691362447347454121402538778⟩,⟨587326061734392015162676144663949,587506915766227840365782616218985⟩,⟨37645632499850009579785477155811,37657348004227766152202105163583⟩,⟨1691848822671342350727265082822,1692370456955658883799413570073⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P074


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P075
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨53847877177573988776031209267116849746,53847877177573988776031209267116849747⟩,⟨296163324476656938268171650969142673603,296163324476656938268171650969142673609⟩,⟨119057656439616089183805003689595354788,119111504316793663172581034898862471641⟩,⟨107695754355147977552062418534233699492,107695754355147977552062418534233699494⟩⟩
def K : DyadicBox := ⟨394033284161179532925877751265221202311,394055105940610267887824837381289534591⟩
def obs : Array DyadicBox := #[⟨9026731976346780518976347689469156493,9028083876546000530144688831090264489⟩,⟨6542902591006094804849365019654369314,6543782422239128862763044568976223596⟩,⟨3424531328107680216545611148335442870,3425175819464899202080421693129925694⟩,⟨1286131364528438899431719804428547194,1286441938646287063810432652624394062⟩,⟨344090500700966199382350269296289815,344186500744952735141269346144428194⟩,⟨65134167050998708030628967070465943,65153825577364846589852559302765303⟩,⟨8675025797729723524900227151343209,8677732658661600397217060170864254⟩,⟨809576603164018764570420487410980,809829197616143728015512736768543⟩,⟨52788607322236989901546111300720,52804656597510711384630674373741⟩,⟨2400751384032992199696164254227,2401447926319356829322035322506⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P075
