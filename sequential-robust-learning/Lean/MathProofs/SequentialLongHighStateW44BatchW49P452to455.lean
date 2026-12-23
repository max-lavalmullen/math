import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P452
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨300543396042940716171228736479675443532,300543396042940716171228736479675443533⟩,⟨1652988678236173938941758050638214939426,1652988678236173938941758050638214939432⟩,⟨664501448650941923454586736356562405649,664801992046984864170757965093042081096⟩,⟨601086792085881432342457472959350887064,601086792085881432342457472959350887066⟩⟩
def K : DyadicBox := ⟨2494716589315441821655243787755141717933,2499024020117402434321339861656649370755⟩
def obs : Array DyadicBox := #[⟨177506134294975802910281196666939,179540467703348675230493430666408⟩,⟨1097556242421578909602668057402675,1108826392153781760991758550391180⟩,⟨5141020918650713185888262520056963,5187715110898672254593483156141353⟩,⟨15896334349025621447803817017054101,16018582260628130459776153079975231⟩,⟨29060433692996861888993626598996216,29232158241744851084257936343514652⟩,⟨25850969905317816898078068686109971,25948380984666315238522456219092704⟩,⟨9406209317960625033882608338180630,9423072111165019395353125282488365⟩,⟨1449090528208910589616727392020738,1449880676343996058273887452868412⟩,⟨120540340611392959472327485415914,120554933873189984432730265293692⟩,⟨6971403462244367497016683643405,6975809063707519264530532605112⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P452


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P453
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨311964864414748518062845556897507337088,311964864414748518062845556897507337089⟩,⟨1715806754281116849345650562936290353984,1715806754281116849345650562936290353990⟩,⟨689754315221008973436951526300388722301,690066280085423721955014371857286229642⟩,⟨623929728829497036125691113795014674176,623929728829497036125691113795014674178⟩⟩
def K : DyadicBox := ⟨2891711684210374789408137598125646809715,2897091632411504716034959209168636919600⟩
def obs : Array DyadicBox := #[⟨60062335330342780920885631958522,60805646356568180087860935585069⟩,⟨409870973084253953913410479691074,414446365668852853745211339124156⟩,⟨2118728070504269394737355763190142,2139865779686019362411071285357543⟩,⟨7367972144616047497314850651621988,7431502168543283189525658364170431⟩,⟨15764653323799798299542741959646346,15873376897152194559657352293835886⟩,⟨17210398226444719403436766221251766,17291118881120141149835722859917675⟩,⟨7684901141937225562910772019033623,7703553084523879927691293313123022⟩,⟨1344668484832567304628097324280103,1345811069814518581569490368183496⟩,⟨114866082722515750994810337451412,114881032437791795608990266633907⟩,⟨6397701889288814849371877870890,6400730510782408396569595256106⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P453


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P454
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨300045784420202013225878382461922090167,300045784420202013225878382461922090168⟩,⟨1650251814311111072742331103540571495918,1650251814311111072742331103540571495924⟩,⟨663401229353066651242417103623309741359,663701275137486853255642982005771663452⟩,⟨600091568840404026451756764923844180334,600091568840404026451756764923844180336⟩⟩
def K : DyadicBox := ⟨2479027828282304853522873372472000907874,2483293996110234673989814156767779392251⟩
def obs : Array DyadicBox := #[⟨185896598854740641349247393252086,188019813868070507745932467748937⟩,⟨1144444168094590246805860448989628,1156151840642076656499272545173501⟩,⟨5337130343920446514918091851069828,5385399826989297352657159555249578⟩,⟨16415032526691732024371400554999648,16540606633560519383592200441980971⟩,⟨29795399678303820551373160442892538,29970211212508242923151769603435396⟩,⟨26268828723890474237339671291819052,26366823292606160614624096245303802⟩,⟨9478521551387246307837242077879380,9495281298370958864272822700559493⟩,⟨1453343354872655021722604698825730,1454118867373766911808987894307931⟩,⟨120825913874881130544059261404919,120840959406301959152698660877658⟩,⟨6999816623584234064382209610819,7004282693231635549279502399771⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P454


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P455
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨312462476037487221008195910915260690453,312462476037487221008195910915260690454⟩,⟨1718543618206179715545077510033933797491,1718543618206179715545077510033933797497⟩,⟨690854534518884245649121159033641386591,691166996994921732870129354944556647285⟩,⟨624924952074974442016391821830521380906,624924952074974442016391821830521380908⟩⟩
def K : DyadicBox := ⟨2910740908002923881800657807037031486594,2916173565374376610397738185605535246951⟩
def obs : Array DyadicBox := #[⟨57234089207659747142464352454616,57944721975812763694717347508200⟩,⟨392232985120574811358020932833565,396627008592763949488205724405361⟩,⟨2036090139980877140877565836377931,2056483494899569761317726310502131⟩,⟨7115525384391073254538893451076222,7177169141045616772889829502441766⟩,⟨15324776707349446393767706802346195,15431136624551735399738132520567933⟩,⟨16878728401988169406282549988640586,16958610259880660094358377598653420⟩,⟨7608025077365071831980197059029379,7626725119340135146675079903528640⟩,⟨1339734332751614067156763535015537,1340892965338232563194885677665065⟩,⟨114650667267172589758675825194305,114666034979016783234749002679654⟩,⟨6376287261124627808116543210005,6379257930606233943379490933671⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P455
