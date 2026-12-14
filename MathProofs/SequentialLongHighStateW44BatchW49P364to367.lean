import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P364
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨249265639673477479364560783665781782699,249265639673477479364560783665781782700⟩,⟨1370961018204126136505084310161799804844,1370961018204126136505084310161799804850⟩,⟨551126329318058706875043892685043521547,551375594957732184354408453468709303333⟩,⟨498531279346954958729121567331563565398,498531279346954958729121567331563565400⟩⟩
def K : DyadicBox := ⟨1375817858008977889309571194348514806592,1377451479879031125016803155491883938275⟩
def obs : Array DyadicBox := #[⟨13006331036056279650776101621006514,13106565134456832097643732416710391⟩,⟨49298378792577110009320622425091178,49620145530713205705580693498578503⟩,⟨137483588333763704378884771347576258,138208378699484123716359471202752957⟩,⟨223820002192444578991427070685072729,224673068651457442587615680087120694⟩,⟨187060344035301672520662568341260934,187489073295651495008463378021223007⟩,⟨75070219049339989652242120460148477,75148125577640568935473022332383143⟩,⟨15519613805170951478546972882743360,15523343781362016718561675158333715⟩,⟨1953663936236969224247709633803990,1954236393804634734053476639502340⟩,⟨170112400572085346463311685441793,170220732146079677725918972767568⟩,⟨10151611460568315658807105239098,10158708151019944219627391189491⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P364


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P365
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨254352263369511446561233635333235170255,254352263369511446561233635333235170256⟩,⟨1398937448532312956086784994332793436402,1398937448532312956086784994332793436408⟩,⟨562372854309989808346887567721782961433,562627206573359319793448801357116196607⟩,⟨508704526739022893122467270666470340510,508704526739022893122467270666470340512⟩⟩
def K : DyadicBox := ⟨1452263994059177013795686033686082541046,1454059526154304690385200127407102226966⟩
def obs : Array DyadicBox := #[⟨8871272354650962604583305919208610,8942737788039033891561940802571061⟩,⟨35471163953800998492269464998448146,35715204136615152164994036576695912⟩,⟨104852511248046382166041621606246180,105442861432742732380880549119371034⟩,⟨183092886753240760063290264221220577,183853443394035719474574911389315198⟩,⟨164959349208170323562011826955041003,165383024437790344855992653541752607⟩,⟨70327685761475542029341194924717234,70412937840893609260913767293275372⟩,⟨14972233138852438780339079502837637,14977069534043607243716370458076868⟩,⟨1888746404050978579776608055564708,1889189508356977266722706316776149⟩,⟨164066777425573135638500210183361,164168342779523433242942505064966⟩,⟨9916482771886916676929771883162,9923740892463396067856618251014⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P365


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P366
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨248332170869381840315365721833948271927,248332170869381840315365721833948271928⟩,⟨1365826939781600121734511470086715495598,1365826939781600121734511470086715495604⟩,⟨549062429792203248937273610974859629230,549310761963072630777588976696693577505⟩,⟨496664341738763680630731443667896543854,496664341738763680630731443667896543856⟩⟩
def K : DyadicBox := ⟨1362393904920946833876772027365441587085,1363999486949700281835537640372982429764⟩
def obs : Array DyadicBox := #[⟨13937262056012081984172457516919250,14043784136735969383473640770095852⟩,⟨52303556062150610447319454351972488,52641572857979681414663527263924915⟩,⟨144290979439777314411287943069593332,145042269989217873415560624497403329⟩,⟨231888203041410274576037363063506719,232757793097896780475285365447823145⟩,⟨191200556053846551751667072294195037,191629492716322336232792553230187463⟩,⟨75927813510586808507057556153145348,76004319922192040161093656456364829⟩,⟨15621009163518416438849699123504589,15624551690041219371592836716924284⟩,⟨1965971773226864422170595451663598,1966567609572541883287983584442792⟩,⟨171208865816758072028376067815549,171318285244216379857967951245828⟩,⟨10190594294592446231682190548319,10197653284599905542311568996308⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P366


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P367
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨255285732173607085610428697165068681027,255285732173607085610428697165068681028⟩,⟨1404071526954838970857357834407877745648,1404071526954838970857357834407877745654⟩,⟨564436753835845266284657849431966853750,564692039568018873370268278129131922435⟩,⟨510571464347214171220857394330137362054,510571464347214171220857394330137362056⟩⟩
def K : DyadicBox := ⟨1466921438099664439183740427021244898761,1468748437076469932740685798562650812362⟩
def obs : Array DyadicBox := #[⟨8260821258483404117440453400665641,8327902673925821950464393011110175⟩,⟨33351043818858068718441829637385324,33582673294942921676807249986076866⟩,⟨99627948259437210622790323467603785,100195503765637944812600992310972376⟩,⟨176210053192920333421378779821689094,176953350563149059155743092086761298⟩,⟨161000057808107332062036386531553519,161422083911463964093142782870636675⟩,⟨69444527282544679713128186966261518,69531065467027369794810693993457816⟩,⟨14872435321075029960877185550427049,14877491670130360628858832818846352⟩,⟨1877253828067229859976702898984727,1877672924617898601097529559667320⟩,⟨162951325865423190200312292578752,163051504636650235461256661870967⟩,⟨9869327661070189466023355597268,9876606548782389285979315388305⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P367
