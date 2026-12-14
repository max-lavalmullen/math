import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P184
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨126763987581939632517745924990345226575,126763987581939632517745924990345226576⟩,⟨697201931700667978847602587446898746162,697201931700667978847602587446898746168⟩,⟨280275176543668527496736240153653295957,280401940531250467129253986078643641187⟩,⟨253527975163879265035491849980690453150,253527975163879265035491849980690453152⟩⟩
def K : DyadicBox := ⟨520313372741568699572523696556160586318,520473082506634154140049330443704446092⟩
def obs : Array DyadicBox := #[⟨4777711463402403577574918935202524295,4783961485815303864589892497902826172⟩,⟨4556276167895298586001123158224264592,4560135095619476050607398928722529069⟩,⟨3411282920829893249771100732072254263,3412549894393724808011185727748503786⟩,⟨1768971361241259606242600874874291911,1769132498926095367006355055714737264⟩,⟨612672115771306694177171753571556967,612798282643361421845303447893307152⟩,⟨141022194428968479883889682227757400,141066279347245068935972004442408827⟩,⟨21593581655556775793883027215299924,21601173583734424230014932291598577⟩,⟨2205776620711018328196822771218581,2206518687030626668431027137814205⟩,⟨151164782254234762037115686599405,151208390591923497094135521474517⟩,⟨7007336282584375838240357211197,7008938481711065469091738294375⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P184


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P185
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨131850611277973599714418776657798614131,131850611277973599714418776657798614132⟩,⟨725178362028854798429303271617892377720,725178362028854798429303271617892377726⟩,⟨291521701535599628968579915190392735843,291653552146877602568294333967050534461⟩,⟨263701222555947199428837553315597228262,263701222555947199428837553315597228264⟩⟩
def K : DyadicBox := ⟨534964128384143732568609560855247867617,535141779979211321176783588149795419338⟩
def obs : Array DyadicBox := #[⟨4239193307697553182678257935014946128,4245384466668488575565845290011973270⟩,⟨4197566524051982832719068488056372157,4201523592606416336104763096747525811⟩,⟨3261992171252350042115812722271952611,3263385577896662109744893417386292668⟩,⟨1736654501107394450100974494821773828,1736824882586385638373245745091514139⟩,⟨612824387086282017586166404475639199,612940338088592853905552258049644996⟩,⟨143111055513907984593901050659644248,143155728453173358890587779998237288⟩,⟨22165579494856912781694187470724839,22173544123245003549477765889775717⟩,⟨2283103991653254697823187570800994,2283892749013577739920047743451436⟩,⟨157269606373476246143974552355998,157315949206741084275916933787345⟩,⟨7308655054950876687198134786382,7310342150626249324011910786922⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P185


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P186
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨125830518777843993468550863158511715803,125830518777843993468550863158511715804⟩,⟨692067853278141964077029747371814436916,692067853278141964077029747371814436922⟩,⟨278211277017813069558965958443469403640,278337107536590913552434509306627915359⟩,⟨251661037555687986937101726317023431606,251661037555687986937101726317023431608⟩⟩
def K : DyadicBox := ⟨517730060260653636849392294093329305155,517886644871137856066063605542202638120⟩
def obs : Array DyadicBox := #[⟨4878606585062898999848148010583083859,4884858270139761347591601828067845408⟩,⟨4622049878076911280687270402844988598,4625887716769443523148748717479088416⟩,⟨3437479891077788806998395620140108721,3438724459045608599478147947214779205⟩,⟨1774020257280991316558068509143621173,1774181208091777288443249533669880539⟩,⟨612318361291999707446211715866223437,612446155905251381067791043844802981⟩,⟨140570543675429964296935354119343771,140614483003124623072716534763827417⟩,⟨21480486035626873812520955904318140,21488008325582513608689834730315003⟩,⟨2191033431396014053775743965508553,2191767129593077608311625285918991⟩,⟨150022093919087343024985051840625,150065219943382602385315584133054⟩,⟨6951457445573511167239744012837,6953044770713442807618064742727⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P186


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P187
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨132784080082069238763613838489632124903,132784080082069238763613838489632124904⟩,⟨730312440451380813199876111692976686966,730312440451380813199876111692976686972⟩,⟨293585601061455086906350196900576628160,293718385141537156145113810739066260288⟩,⟨265568160164138477527227676979264249806,265568160164138477527227676979264249808⟩⟩
def K : DyadicBox := ⟨537761000819113603334585259796532106391,537942119188930815617275321925714626752⟩
def obs : Array DyadicBox := #[⟨4142792875198081342908531204415138256,4148964195114865168789006653404838453⟩,⟨4131899448458900696739603323490680480,4135871364442122972911473366878099511⟩,⟨3233489475483619707698460143619392277,3234906789561497809816358485334862691⟩,⟨1729870943844067051937291155385208263,1730045400812479142312315009080894616⟩,⟨612529308020507519039997448891641680,612643129795417643166002252769082961⟩,⟨143425029444088259351950424492623522,143469769243762303935366864994502550⟩,⟨22262134766534744137071832201676854,22270166181807520459681730204308352⟩,⟨2296715424430609115165592186155805,2297512944862124563778542833119735⟩,⟨158366401100911182469421913656420,158413266155712184914265846301101⟩,⟨7363342908941320288992873725026,7365046339519995677412803386927⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P187
