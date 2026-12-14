import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P188
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨124978542390628747491999509066021360528,124978542390628747491999509066021360529⟩,⟨687381983148458111205997299863117482904,687381983148458111205997299863117482910⟩,⟨276327557225680160704810914544973228127,276452535768070789452302914054039249491⟩,⟨249957084781257494983999018132042721056,249957084781257494983999018132042721058⟩⟩
def K : DyadicBox := ⟨515400018770855815469660994637901230593,515553794634474180495512168546606975597⟩
def obs : Array DyadicBox := #[⟨4971151537048622423220156289302700500,4977402253616499936775751520721985726⟩,⟨4682005764114050947126630713763952572,4685823544368798978483770101293399722⟩,⟨3461039554304502554764797586186331855,3462263909373585728390820777158365145⟩,⟨1778382032171832596110154083270581167,1778544207676420119356260687743911100⟩,⟨611906856971900043769755027849228094,612036072539994661777271970512902449⟩,⟨140140158999546983106130601656239385,140183956141620467747953601907363362⟩,⟨21375143462452131737772818955744136,21382601949270375913033927038418872⟩,⟨2177434837324225371447007288964777,2178160953338520228255500947863636⟩,⟨148973411392938618175100720314830,149016102249785726860997976349243⟩,⟨6900305905914492461120943877624,6901879833719096614028236906537⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P188


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P189
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨133636056469284484740165192582122480178,133636056469284484740165192582122480179⟩,⟨734998310581064666070908559201673640979,734998310581064666070908559201673640985⟩,⟨295469320853587995760505240799072803673,295602956910057280245245405991654926157⟩,⟨267272112938568969480330385164244960356,267272112938568969480330385164244960358⟩⟩
def K : DyadicBox := ⟨540343816202181203162962935540946754597,540528147724038023383664070840537100290⟩
def obs : Array DyadicBox := #[⟨4055553202128027108487608657453790998,4061704011777079560301547411919629244⟩,⟨4072063489083986605181597028699177093,4076048077951440603306090619763486818⟩,⟨3207200751391328968632152926156521536,3208640048715644226002508898697314736⟩,⟨1723457374246618968558686213653267470,1723635651417033322577964669857322519⟩,⟨612173599998514152868024480738330513,612285407770230747513277501191299270⟩,⟨143692587920234915494301394098323116,143737376728089473185793005536913215⟩,⟨22347907949135335992921706679153660,22355999780872266987500588932215826⟩,⟨2308974519036900985860099052664688,2309780088231094062342757915233048⟩,⟨159360755206631833687033029481948,159408102653358872811578696029094⟩,⟨7413084550492964216708525731183,7414803107885396058568928728111⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P189


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P190
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨124228027677179085004148883810976689699,124228027677179085004148883810976689700⟩,⟨683254152224484967522818860960371793344,683254152224484967522818860960371793350⟩,⟨274668169194242956944173182106069460924,274792397221920136029177330989880437617⟩,⟨248456055354358170008297767621953379398,248456055354358170008297767621953379400⟩⟩
def K : DyadicBox := ⟨513369183521444221154436245052407379636,513520519097465912299680943547014985957⟩
def obs : Array DyadicBox := #[⟨5053005765962634975082642831057423427,5059253664696830923199842992002385893⟩,⟨4734742952545011360991421738299971924,4738542429151546827789516979172595620⟩,⟨3481509069657798634644969165548739713,3482715811238177254302199007846583941⟩,⟨1782028120997983073916006516998744033,1782191603947061553602712784632969403⟩,⟨611474240942943801474153098987125547,611604657785300482967582953829976104⟩,⟨139746777156628205124177986934822048,139790441946491143776537064026118404⟩,⟨21280693385393944199448359727232581,21288095499261723242199430796784651⟩,⟨2165345068343567142524778890012967,2166064549176941681485184227892807⟩,⟨148045154665681152150538929347648,148087466093635346432287325087477⟩,⟨6855128535094573484219607370455,6856690798223860660867554611676⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P190


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P191
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨134386571182734147228015817837167151007,134386571182734147228015817837167151008⟩,⟨739126141505037809754086998104419330538,739126141505037809754086998104419330544⟩,⟨297128708885025199521142973237976570876,297263095456207933668370989055813738030⟩,⟨268773142365468294456031635674334302014,268773142365468294456031635674334302016⟩⟩
def K : DyadicBox := ⟨542643096039731764526572464201057057350,542830297392601066875061262815512458508⟩
def obs : Array DyadicBox := #[⟨3979315693106833185130264817371001951,3985446551907205013493308501707418013⟩,⟨4019446212892258416043956991715505330,4023441264535710541536709190713602220⟩,⟨3183833040214512635137332879179687806,3185291822529270289189019286088501314⟩,⟨1717634304967881060316050932922639151,1717816408941342874716864461607782256⟩,⟨611792341271618671777812306279310659,611902318571755771827964430000164761⟩,⟨143913204405016443862696194077834448,143958026622133637279998995656160072⟩,⟨22421585056152255836885954238403217,22429729650257042753568344702046158⟩,⟨2319641830955795469520210143065372,2320454529780468294829460913093539⟩,⟨160231306175378487385768173850417,160279083189334380684852422312977⟩,⟨7456764348397224163455440983059,7458496407527595497867131540746⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P191
