import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P044
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨31484924844076862748001034909450127367,31484924844076862748001034909450127368⟩,⟨173167086642422745114005692001975700518,173167086642422745114005692001975700524⟩,⟨69613168830253943535830288184794231608,69644653755098020398578289219703681739⟩,⟨62969849688153725496002069818900254734,62969849688153725496002069818900254736⟩⟩
def K : DyadicBox := ⟨378476177286447646204387459152611596313,378483342943779676803900354146131295180⟩
def obs : Array DyadicBox := #[⟨6432716799912487431849035113026205265,6433020158834541631769088913669759909⟩,⟨4570232040967331389107301927562783236,4570580755203766820007619413719761495⟩,⟨2305832586306973836346993585134252059,2306118791050607805536338874182556267⟩,⟨825440220976953067899097900291238066,825578636440729578421559281474164923⟩,⟨209402166116366856982571570982387151,209445273581256934448819469478052444⟩,⟨37590468645048567829218525888119938,37599413036720610173546878164288352⟩,⟨4767360011660679736019969480694107,4768616987670576794149927018290994⟩,⟨426447861377570615237540308479266,426568591328596323157934796018619⟩,⟨26862268390345373404143675596514,26870236617666207793418130308114⟩,⟨1189740926082546814738034074873,1190103541671819755628575828207⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P044


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P045
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨36571548540110829944673886576903514923,36571548540110829944673886576903514924⟩,⟨201143516970609564695706376172969332076,201143516970609564695706376172969332082⟩,⟨80859693822185045007673963221533671494,80896265370725155837618637108110575012⟩,⟨73143097080221659889347773153807029846,73143097080221659889347773153807029848⟩⟩
def K : DyadicBox := ⟨381252014311909957813972908794190709141,381261753268899980342944033865657612385⟩
def obs : Array DyadicBox := #[⟨7212386953782093936835737991918112040,7212848087616176528035779167341884946⟩,⟨5140130435145279489787269862370661113,5140581754597141169017899519095958956⟩,⟨2608734503892068456991623013747748550,2609104148878618267239357494317648726⟩,⟨941523887347152151319697531846558692,941702086736258716466261379993651530⟩,⟨241180345843783475682865689464726961,241235601764229731555391662604491409⟩,⟨43752227103735509881439172366498005,43763628020886318429942970869675974⟩,⟨5607969420185504346476889807899999,5609560539856604386149377295927752⟩,⟨506744150314925691676652455317917,506895705897145290832819456600699⟩,⟨32215104502022648616336261600235,32225009885314082001812198570659⟩,⟨1438254779206868270153749373534,1438700505536923438590462545237⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P045


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P046
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨30551456039981223698805973077616616595,30551456039981223698805973077616616596⟩,⟨168033008219896730343432851926891391272,168033008219896730343432851926891391278⟩,⟨67549269304398485598060006474610339291,67579820760438466821758812447687955911⟩,⟨61102912079962447397611946155233233190,61102912079962447397611946155233233192⟩⟩
def K : DyadicBox := ⟨378013809045351860184438803804064342514,378020547858528660568524966656631002487⟩
def obs : Array DyadicBox := #[⟨6278870738406185324877615850731799424,6279150058445030041987296798701520111⟩,⟨4458714301508910126901134224082335745,4459044860995450548799904926552551751⟩,⟨2247427918806972948357063409123563431,2247699337124544599164959617650750007⟩,⟨803460479408248468152838756239582943,803591827273758203138777604884656049⟩,⟨203496898107595445052656291058212339,203537839571514852383485220597083334⟩,⟨36464988249724156910808764076086533,36473492453374777214843145307570953⟩,⟨4616028127111479380969939574374031,4617224824573093771320960061030989⟩,⟨412155093380542723883736776615579,412270213761970577367908892006442⟩,⟨25917187982943922184820219025162,25924799757270183587912208923684⟩,⟨1146092913501716163348570684724,1146440022274678109975443919491⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P046


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P047
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨37505017344206468993868948408737025695,37505017344206468993868948408737025696⟩,⟨206277595393135579466279216248053641322,206277595393135579466279216248053641328⟩,⟨82923593348040502945444244931717563811,82961098365384709414438113880126300840⟩,⟨75010034688412937987737896817474051390,75010034688412937987737896817474051392⟩⟩
def K : DyadicBox := ⟨381808915819679865298986852016842883203,381819173252816663178641007732423173875⟩
def obs : Array DyadicBox := #[⟨7344200842612454027405559513038079949,7344696402163205097325942919344977121⟩,⟨5237476925880472436405807484324818574,5237947544939965293716453934316287741⟩,⟨2661395457629594613500551924579739807,2661780759487313148813559738050807452⟩,⟨962131288710946110951236490301535917,962316941199821822227489975873485382⟩,⟨246938546929904650321459477137734681,246996072800059528920279368523375689⟩,⟨44888894192035881226202521813347343,44900752294993898702362222740107678⟩,⟨5765269828020210709368083641443217,5766922779706205522645506237291050⟩,⟨521928878990960194858328392700538,522086093541433105353474478004314⟩,⟨33234550488352202731268533255355,33244807720878265439893485205191⟩,⟨1485776871048113173716081510452,1486237483941702261484928130865⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P047
