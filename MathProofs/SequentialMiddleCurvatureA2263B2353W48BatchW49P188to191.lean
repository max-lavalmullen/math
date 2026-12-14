import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P188
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨284042141796883517027271611513684910291,284042141796883517027271611513684910292⟩,⟨642787366886347399032715656855468951987,668351159648066915565170101891700593918⟩,⟨628017175512909456147297533056757336653,628301217654706339664324804668271021567⟩,⟨437580730392361520814939171877992182078,437778641170467518789075281860750206591⟩⟩
def K : DyadicBox := ⟨4068259456747149512890601388750572350795,4076492857226019087617246928192950484453⟩
def mask : ℕ := 1267650600228229049652961345535
def R : DyadicBox := ⟨-119317718798447145210114126967225272,-109909913465719388022504731801287391⟩
def obs : Array DyadicBox := #[⟨-4456841630690608514558300491014411854,-3916859718663069703778641165535741802⟩,⟨-10447007288558017104560834181513686465,-9731967305307111819407432499697775027⟩,⟨-5014985640140680607091564735303729377,-4688591354790819708998577479457317096⟩,⟨-1962643528549639954245564052672352191,-1823041657062425375122486171865767816⟩,⟨-327584971090528136876610524477647529,-297492257884043035238145400522325217⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P188



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P189
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨303718310157464738045829983141187454950,303718310157464738045829983141187454951⟩,⟨687314535886342702197713251848507210551,714649183800514528621837950331214081500⟩,⟨671521183758154535819330092725165462894,671824902068312000557375922708306650352⟩,⟨534961807040255326688761178147579978784,535203761724579277537557542316800955718⟩⟩
def K : DyadicBox := ⟨5193140921191019597975642567482349443455,5204800362168633741689351563561299881825⟩
def mask : ℕ := 1267650600228229400397170606079
def R : DyadicBox := ⟨-140761945474547541754143524075669714,-127898939602725942269546392729565425⟩
def obs : Array DyadicBox := #[⟨-5334474096174941656081496960647236798,-4588123443997152029499017808231100731⟩,⟨-13167280368160785941168600542912844795,-12038506667654940175520625697410943193⟩,⟨-5271242401098612873632126122893023227,-4974103753788344091250455997132012438⟩,⟨-2014318461506838667761391115744325783,-1828662409845937007463953471219866421⟩,⟨-413243607953413901466172344603307767,-376922211393497329055212898419042560⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P189



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P190
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨282336426539043375009429281388583385680,282336426539043375009429281388583385681⟩,⟨638927333257855157646338463782364201793,664337611646369061397187099107336706508⟩,⟨624245839077824902145848141150157865738,624528175504363945520857570431546449127⟩,⟨429744763615206905861194744803825895871,429939130310645714954754760518345943776⟩⟩
def K : DyadicBox := ⟨3986135508392476069664348766369163395378,3994129008667053186107071454826554345586⟩
def mask : ℕ := 1267650600228227923753054502911
def R : DyadicBox := ⟨-101513119967975366886667041492567188,-93394233279017872091868339320954688⟩
def obs : Array DyadicBox := #[⟨-4377583265534624382523564308692773654,-3852926779463122220145556090747930436⟩,⟨-10242175676198897399789533611366003056,-9555542628896063204293339664815445231⟩,⟨-5025315027573712190556881573471987093,-4638280332176323436088560740974361172⟩,⟨-1950658720665988040476580840543900336,-1815553771826740688504210224668684560⟩,⟨-314264505161244886481231830481723514,-295360736658541703322377973189769284⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P190



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P191
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨305424025415304880063672313266288979561,305424025415304880063672313266288979562⟩,⟨691174569514834943584090444921611960745,718662731802212382789820953115577968910⟩,⟨675292520193239089820779484631764933809,675597944218654394700843156945031222792⟩,⟨544025733092371475552385492379233808560,544271787245737541348655228015768966331⟩⟩
def K : DyadicBox := ⟨5308299255851409795548474103438953843635,5320322822357106908153956878872261696191⟩
def mask : ℕ := 1267650600228229398198147350527
def R : DyadicBox := ⟨-123305411983911585638265940251019691,-111528109867469983833330543066207217⟩
def obs : Array DyadicBox := #[⟨-5404998261242106959692259412093413322,-4638230881879047492583848920742920061⟩,⟨-13435701214723497442053053713057870917,-12262907296271255154521292384083682289⟩,⟨-5340671733721357038461525093152572276,-4965331097521120112121009728073217193⟩,⟨-2011117554169234688364539986413914327,-1822317487286760048054954461576807864⟩,⟨-421029090433878573916833672420449540,-382787188722145124473179650878156772⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P191
