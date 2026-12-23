import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P036
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨13856489034066962408487648754386549521,13856489034066962408487648754386549522⟩,⟨76210689687368293246682068149126022365,76210689687368293246682068149126022371⟩,⟨30636697254322053885166191395948660990,30650553743356120847574679044703047543⟩,⟨27712978068133924816975297508773099042,27712978068133924816975297508773099044⟩⟩
def K : DyadicBox := ⟨372143937725252312352161675551540025833,372145302390733906278016752306466429837⟩
def obs : Array DyadicBox := #[⟨3068737321540735736698715401384185041,3068777542099738182675258190300511786⟩,⟨2166682917030623664883816851558473889,2166756601174778917228945122266184530⟩,⟨1079963699481569100389066969056276366,1080024628802620942853762927698038126⟩,⟨379910675095235206637075437536634242,379940474859937002766505745083999380⟩,⟨94284519515666064469348252431394499,94293940671301332073180215028351816⟩,⟨16499486567740125256878017212912094,16501478536578755501409321640380538⟩,⟨2034804250687521952112255253050950,2035090606129443369416974207635651⟩,⟨176735875844732075480233973057716,176764118978555664955042991548367⟩,⟨10804156150721161149390280800846,10806077698570101163044203653378⟩,⟨464547839771941827224858729514,464638327732985875123332651644⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P036


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P037
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨26977394996445653207117304137425635853,26977394996445653207117304137425635854⟩,⟨148375672480451092639145172755840997191,148375672480451092639145172755840997197⟩,⟨59647020337141339240936359447848080870,59673997732137784894143476751985506510⟩,⟨53954789992891306414234608274851271706,53954789992891306414234608274851271708⟩⟩
def K : DyadicBox := ⟨376376684216448241180999608722253027900,376381915807717806113507876413355737970⟩
def obs : Array DyadicBox := #[⟨5661161897987608523991076028406940303,5661362261962747537078842855133911866⟩,⟨4013211565393021878586111817235586173,4013475397181931366868930912505300701⟩,⟨2016222721519908461667708996267648065,2016439708114378703561072125321823383⟩,⟨717456581047606623898739562125664803,717561849160793627070803147220121485⟩,⟨180678214851366569450078034437221691,180711136919037937464023213950301476⟩,⟨32168284775830032104703473319864563,32175152042785121549205074744391225⟩,⟨4044476561656660834337043374776691,4045447841549283847559761539395532⟩,⟨358654419292350708380936480061779,358748415550811150594996433425435⟩,⟨22404068982409074263306263896250,22410326963959126437794738277492⟩,⟨984650682370901167727303235622,984938286905000525450958373081⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P037


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P038
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨13658059007504705825885102093250684715,13658059007504705825885102093250684716⟩,⟨75119324541275882042368061512878765932,75119324541275882042368061512878765938⟩,⟨30197968465592904581031960728177263904,30211626524600409286857845830270514592⟩,⟨27316118015009411651770204186501369430,27316118015009411651770204186501369432⟩⟩
def K : DyadicBox := ⟨372101050860695714835915092012236008495,372102376568144081288025752880655588973⟩
def obs : Array DyadicBox := #[⟨3026442679112189204503504963909217121,3026481635299178792794584376437176127⟩,⟨2136739806572717746158562693696762616,2136811434971019182426097744078616753⟩,⟨1064958631557165188419225939221470426,1065017864710992502316603866457843301⟩,⟨374590372398556915812717575158168623,374619345324087697494294871700745658⟩,⟨92950560113982930756700071584983479,92959721018928589136785666959553826⟩,⟨16263143059423950560794516781326750,16265080306949393472243224355789056⟩,⟨2005239314095408335283708141028006,2005517855704177161470805111855183⟩,⟨174127048264438318917251527227602,174154526779153129742103662792787⟩,⟨10641925792644669897996769278085,10643795789738236980232670838732⟩,⟨457445293898727595742499807752,457533379200786226220725973315⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P038


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P039
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨27175825023007909789719850798561500659,27175825023007909789719850798561500660⟩,⟨149467037626543503843459179392088253624,149467037626543503843459179392088253630⟩,⟨60085749125870488545070590115619477957,60112924950893496454860309966418039460⟩,⟨54351650046015819579439701597123001318,54351650046015819579439701597123001320⟩⟩
def K : DyadicBox := ⟨376462067380368727369761971534436671072,376467377420647625513150642195775233925⟩
def obs : Array DyadicBox := #[⟨5696604090743020080688020901899840152,5696808343015932774752668492646439134⟩,⟨4038688258155511678297875577240419778,4038955664371012926835004444478448228⟩,⟨2029364242131102720743528991462669909,2029584148208249392564381461770353993⟩,⟨722306284747576669993628424719918396,722412954405301160560137288410882503⟩,⟨181953689150355948116100117940696711,181987043346944078019528963880065711⟩,⟨32406365930675807233099063207000969,32413321713189429512165993863418033⟩,⟨4075893619672140697767457276398433,4076877142201152518252171406127596⟩,⟨361575070628681982841362267553483,361670220314611272446921863705074⟩,⟨22594790248776618138904036177079,22601122628287597958736656736325⟩,⟨993378448170094248849155142867,993669347906384419747657677246⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P039
