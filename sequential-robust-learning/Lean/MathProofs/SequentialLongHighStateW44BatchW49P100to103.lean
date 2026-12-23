import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P100
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨74341308207735828134510389614180003390,74341308207735828134510389614180003391⟩,⟨408877195142547054739807142877990018645,408877195142547054739807142877990018651⟩,⟨164368632447303916005402471436951987495,164442973755511651833536981826566167501⟩,⟨148682616415471656269020779228360006780,148682616415471656269020779228360006782⟩⟩
def K : DyadicBox := ⟨416501311742291687495320770834175566117,416545276810014864992492168533379741097⟩
def obs : Array DyadicBox := #[⟨9397078651556688009720665962902815370,9400091519428049037119754025978330129⟩,⟨7073356457903729819741028529741782286,7075034328735283745187507450776873634⟩,⟨3942651200281455718197887050363780364,3943431990318330832560895742061820062⟩,⟨1590321881338959890206671127908835836,1590722741451786666230298375770398443⟩,⟨454925080342919094620097090805880468,455056286237184069961612346755120884⟩,⟨91022306152291572059800091728970960,91050303054863837282085790654838821⟩,⟨12638505623844757686929329861409481,12642437838343082882843475084443920⟩,⟨1213409534347829449003211124633804,1213775418450528399235800884636605⟩,⟨80473919505526665724604064638222,80496609228148841964854543854803⟩,⟨3688671500436128639870075518185,3689614968358482304113959951509⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P100


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P101
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨75382933237477095789374437655798009650,75382933237477095789374437655798009651⟩,⟨414606132806124026841559407106889053075,414606132806124026841559407106889053081⟩,⟨166671665388061858790306881656969399336,166747048321299335886096256094625197349⟩,⟨150765866474954191578748875311596019300,150765866474954191578748875311596019302⟩⟩
def K : DyadicBox := ⟨417874732373041882361082381248262513291,417920087229563849256910853428680748172⟩
def obs : Array DyadicBox := #[⟨9367595109310205199387194327592786939,9370703107400107874029435210992152534⟩,⟨7069254885578020776032278876827351699,7070984005055524502109525221409984829⟩,⟨3956319223441527404663287600653123989,3957098018126658387423718930996980718⟩,⟨1602625575037545861959328062263282110,1603027916013192495292964592319392957⟩,⟨460127813931943688140102693782469962,460260284787637296763142395879801921⟩,⟨92321133259672218154886226091449195,92349515718169420721779323925797492⟩,⟨12843656213193255909622659310356734,12847650983037488073048041419763434⟩,⟨1234578439239834069367823521567796,1234950254473472712090909473322602⟩,⟨81927852974452923084538408030023,81950882725500157375509414759609⟩,⟨3755995627391501813081929880471,3756950968433897891718468275025⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P101


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P102
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨73311890551054871160931022101701012551,73311890551054871160931022101701012552⟩,⟨403215398030801791385120621559355569030,403215398030801791385120621559355569036⟩,⟨162092590008382320136818489866860938750,162165901898933375007979420888962639766⟩,⟨146623781102109742321862044203402025102,146623781102109742321862044203402025104⟩⟩
def K : DyadicBox := ⟨415167105667376877904439475576226845152,415209724555838891544628247487840970212⟩
def obs : Array DyadicBox := #[⟨9422016947256283840986167819522117373,9424936314005663626295158767463358206⟩,⟨7074666614069810459653839701235549708,7076294509977534380496195205699941790⟩,⟨3927983323191102247497283710625774344,3928765615824298709815418499846957230⟩,⟨1577852115543860967802733332980401836,1578251182738077543201440928407686112⟩,⟨449733737563935292394993795504420735,449863642378213337147250860841495358⟩,⟨89734723026489348499438246097948737,89762336301259405504460125610942388⟩,⟨12435749682774882703184257308054965,12439620315903740867914117666921137⟩,⟨1192515113155020948290988870311567,1192875171222888809393735903735470⟩,⟨79039269960942355361134140262310,79061624833749105731322415528106⟩,⟨3622220411066567704952432672161,3623152113290893721131052237114⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P102


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P103
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨76412350894158052762953805168277000488,76412350894158052762953805168277000489⟩,⟨420267929917869290196245928425523502684,420267929917869290196245928425523502690⟩,⟨168947707826983454658890863227060448078,169024120177877612711653817032228725082⟩,⟨152824701788316105525907610336554000976,152824701788316105525907610336554000978⟩⟩
def K : DyadicBox := ⟨419255374319087962108938493139654234187,419302130392347673121506686833734884208⟩
def obs : Array DyadicBox := #[⟨9334338891995585001415049596157181090,9337541324909384641487800008350470919⟩,⟨7062501294092653844851356574820459971,7064281319506429698142567347432884380⟩,⟨3968675594489403109631190877845968580,3969452300156790659128800201135853316⟩,⟨1614472622181130198241524428330102653,1614876094026294303017106724412433177⟩,⟨465218278608347202539903934122554751,465351948800637882767204332503023268⟩,⟨93600322245173945433317012755629330,93629083325199220697215042619157577⟩,⟨13046330805403705910018438965841285,13050387668937706048180184208965071⟩,⟨1255520176677972392529694687568351,1255897891669313267192234465875460⟩,⟨83366675467735708545259893714160,83390042579233907873478667648050⟩,⟨3822602586121184529766209173618,3823569633812058204231922602219⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P103
