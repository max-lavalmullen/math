import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P048
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨29699479652765977722254618985126261320,29699479652765977722254618985126261321⟩,⟨163347138090212877472400404418194437260,163347138090212877472400404418194437266⟩,⟨65665549512265576743904962576114163778,65695248991918342721627217195099290043⟩,⟨59398959305531955444509237970252522640,59398959305531955444509237970252522642⟩⟩
def K : DyadicBox := ⟨377604423651033306542796760562556593779,377610784959663772636664983662940858453⟩
def obs : Array DyadicBox := #[⟨6135686465552753537386271373602875171,6135945255822071670665499087815771562⟩,⟨4355144349640409642832296997898864824,4355458580714631242344158509743690569⟩,⟨2193391439981760217000588780093817801,2193649551568419757125162105195131665⟩,⟨783222313299649139268187649758935263,783347295016771631188673737661404534⟩,⟨198087366873931598554150735406234089,198126354807941200743199892051237413⟩,⟨35439019583881019262537426510278153,35447126103213090243618954282066905⟩,⟨4478666891362761420009722773582862,4479809011617962426995458057309205⟩,⟨399227190057896766774246326358727,399337217514443892070141015865475⟩,⟨25064635335728498839862328775327,25071922392132559049199427621737⟩,⟨1106791593899568455754821907803,1107124518247450882391208876976⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P048


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P049
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨38356993731421714970420302501227380970,38356993731421714970420302501227380971⟩,⟨210963465522819432337311663756750595335,210963465522819432337311663756750595341⟩,⟨84807313140173411799599288830213739324,84845670133904833514569709132714966708⟩,⟨76713987462843429940840605002454761940,76713987462843429940840605002454761942⟩⟩
def K : DyadicBox := ⟨382330185986094555686630701169485987088,382340929389094588357752292102548243110⟩
def obs : Array DyadicBox := #[⟨7461334873977323236978021639686993317,7461863228820247131543151441523642151⟩,⟨5324291640452627327939968152898440786,5324780158753130680062481498000117285⟩,⟨2708641372172726923991833990537734642,2709041006672893924642598656482188420⟩,⟨980747090644739482003523066805819320,980939564764049557139863799174310704⟩,⟨252174200924491442575813502733259982,252233803567887421045820740034725397⟩,⟨45928068045866102927025406025684036,45940344090166863769899306440938148⟩,⟨5909680694380753257180170323559641,5911390093465098515425068836349178⟩,⟨535910251765964150133952472239985,536072621690591280417195625312003⟩,⟨34174927806971336146941114095630,34185504619154741424495781184578⟩,⟨1529653315755637575827813619680,1530127394664315334429292692200⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P049


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P050
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨28948964939316315234403993730081590491,28948964939316315234403993730081590492⟩,⟨159219307166239733789221965515448747700,159219307166239733789221965515448747706⟩,⟨64006161480828372983267230137210396575,64035110445767689298501634130940478169⟩,⟨57897929878632630468807987460163180982,57897929878632630468807987460163180984⟩⟩
def K : DyadicBox := ⟨377253736675589177632001074979359839368,377259774926571696941874255455585415164⟩
def obs : Array DyadicBox := #[⟨6007410044743767569546347372463314472,6007651631435536652912847421468665924⟩,⟨4262523016186758839002211799593907619,4262823070303344147061850242560879042⟩,⟨2145222839245108880228840402815553156,2145469390978145455310585167419617590⟩,⟨765256128010487028416360792230225072,765375574541034967652276502069556563⟩,⟨193306465676967859828063405243270425,193343753033188379905671152003602592⟩,⟨34536172982759608116222904578317753,34543932765259738677479563805624350⟩,⟨4358252571808786332425966320127691,4359347011262370743620117187197699⟩,⟨387930358140299354032753760847657,388035925122174533815023729666653⟩,⟨24321492409157442148586850258955,24328494205159824402448406465892⟩,⟨1072594902873955124417620802918,1072915320543066187515558265433⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P050


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P051
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨39107508444871377458270927756272051799,39107508444871377458270927756272051800⟩,⟨215091296446792576020490102659496284894,215091296446792576020490102659496284900⟩,⟨86466701171610615560237021269117506527,86505808680055486937695292196873778582⟩,⟨78215016889742754916541855512544103598,78215016889742754916541855512544103600⟩⟩
def K : DyadicBox := ⟨382799686046293976739681678736275047868,382810867705851417945855094973191694751⟩
def obs : Array DyadicBox := #[⟨7561978784398921581317491189418082305,7562537091542787240096958484986545575⟩,⟨5399140535516122826208257546195232987,5399645088638609851255496214962844354⟩,⟨2749607685015634756153206415798020568,2750019963714761790415971493223735118⟩,⟨996992661093279514470619077249109607,997191153164875849582231980078308268⟩,⟨256770675016444502276672273676200040,256832109366289094303447664741638215⟩,⟨46844896280505254635563254535613758,46857540737578151790943627752101975⟩,⟨6037564121423121079948308923022399,6039323224604936592584372938975681⟩,⟨548323171932953670750295476879899,548490073350648844671517667268305⟩,⟨35011108136860306443415316824381,35021965119520784981309531353147⟩,⟨1568696551732153687761958082659,1569182392950800595633744630763⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P051
