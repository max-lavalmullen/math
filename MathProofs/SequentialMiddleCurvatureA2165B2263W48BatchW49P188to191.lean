import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P188
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨284042141796883517027271611513684910291,284042141796883517027271611513684910292⟩,⟨614951236990252814364043038927127830779,642787366886347399032715656855468951991⟩,⟨628017175512909456147297533056757336653,628301217654706339664324804668271021567⟩,⟨437580730392361520814939171877992182078,437778641170467518789075281860750206591⟩⟩
def K : DyadicBox := ⟨4068259456747149512890601388750572350795,4076492857226019087617246928192950484453⟩
def mask : ℕ := 1267650600228223490521856737279
def R : DyadicBox := ⟨-121863626784999270640427831364242315,-111585507475046064170049050223266998⟩
def obs : Array DyadicBox := #[⟨-4708656077194642720383131002069120182,-4130552857347774465467285937838001649⟩,⟨-10337371594580499657838194894698281570,-9626876157388670823098978255654731571⟩,⟨-5208549725370921080520448444862921870,-4772280067892776952667583311273685417⟩,⟨-2100187832638866289035055464125025716,-1946874501862426259475685544186986895⟩,⟨-328177413812656365831319823939519610,-293253426667798470106816295554172879⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P188



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P189
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨303718310157464738045829983141187454950,303718310157464738045829983141187454951⟩,⟨657550141490911157869221913500670839966,687314535886342702197713251848507210555⟩,⟨671521183758154535819330092725165462894,671824902068312000557375922708306650352⟩,⟨534961807040255326688761178147579978784,535203761724579277537557542316800955718⟩⟩
def K : DyadicBox := ⟨5193140921191019597975642567482349443455,5204800362168633741689351563561299881825⟩
def mask : ℕ := 1267650600228229379506386763775
def R : DyadicBox := ⟨-144065406652297259085573054977368327,-129864463222211407410034386218527723⟩
def obs : Array DyadicBox := #[⟨-5813319890584702683006154617974959639,-5005937901277365937794210765725516431⟩,⟨-13004466055640321284904033582339731389,-11844317228097943401434267786742676492⟩,⟨-5369873283751021145266676265574419795,-4940060802292886285781039819319593186⟩,⟨-2211654345800871132589389797495305367,-1995203266287348193752413024198155373⟩,⟨-416131214701550692897064094788635698,-386649712691137194324085121191298626⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P189



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P190
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨282336426539043375009429281388583385680,282336426539043375009429281388583385681⟩,⟨611258363457028906895414394206283029997,638927333257855157646338463782364201797⟩,⟨624245839077824902145848141150157865738,624528175504363945520857570431546449127⟩,⟨429744763615206905861194744803825895871,429939130310645714954754760518345943776⟩⟩
def K : DyadicBox := ⟨3986135508392476069664348766369163395378,3994129008667053186107071454826554345586⟩
def mask : ℕ := 1267650600228205757598323965951
def R : DyadicBox := ⟨-103469667790234883858091255875790611,-94998852545903179234505984112551796⟩
def obs : Array DyadicBox := #[⟨-4614118371679890739841202631998737600,-4052602039616571270765985646525736685⟩,⟨-10139329331992789083606127946090939795,-9457914884394876640497556283953672939⟩,⟨-5176241577819215305113544234296306490,-4772067737622689939300906821652763825⟩,⟨-2082840551728355666338265295719641562,-1935218149242308269809934044191540573⟩,⟨-319757183282883947300258680529249976,-286193061562155039069766405022938724⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P190



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P191
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨305424025415304880063672313266288979561,305424025415304880063672313266288979562⟩,⟨661243015024135065337850558221515640749,691174569514834943584090444921611960749⟩,⟨675292520193239089820779484631764933809,675597944218654394700843156945031222792⟩,⟨544025733092371475552385492379233808560,544271787245737541348655228015768966331⟩⟩
def K : DyadicBox := ⟨5308299255851409795548474103438953843635,5320322822357106908153956878872261696191⟩
def mask : ℕ := 1267650600228229379506386763775
def R : DyadicBox := ⟨-126041263785380526497686914165529901,-113418411016226050845021471308461998⟩
def obs : Array DyadicBox := #[⟨-5908087926760661227475007610160311371,-5077341603760310029888725543357399614⟩,⟨-13269353213949525961167742019376096055,-12063609183361581888315022624417101143⟩,⟨-5388671381567182662475304793624846598,-4953057741407730935205363861972072054⟩,⟨-2213065669674339766753908873554961417,-1991766456816992010731728373582359775⟩,⟨-424829889763138409581072259192549098,-393790493736975501858714927976283659⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P191
